/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **A fiber midrange minimizes uniform prediction error from partial cube observations.**
Keep one bit block and hide the other. For each observed input write $l,u$ for the extreme
scores over all completions. Error at most $t$ is possible exactly when all intervals
$[u-t,l+t]$ contain the selected predictions. The optimum is half the largest fiber width;
the midranges attain it, and the same intervals at the optimum describe every minimizer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.15, p. 37, asks for the mean of a restriction after fixing
coordinates. For an observed bit block and a free bit block, the optimum uniform-error
predictor, the half-oscillation formula and all admissible centers on each fiber are proved
here; this is not the exercise's mean formula. -/
theorem observed_coordinate_minimax_fit {m n : ℕ} (f : BoolCube m → BoolCube n → ℝ) :
    let fits := fun (g : BoolCube m → ℝ) (t : ℝ) => ∀ x y,|f x y-g x| ≤ t
    ∃ l u : BoolCube m → ℝ,
      (∀ x,IsLeast (Set.range (f x)) (l x) ∧ IsGreatest (Set.range (f x)) (u x)) ∧
      ∃ a : BoolCube m, (∀ x,u x-l x ≤ u a-l a) ∧
      (∀ g t,fits g t ↔ ∀ x,g x ∈ Set.Icc (u x-t) (l x+t)) ∧
      (let t := (u a-l a)/2; IsLeast {s : ℝ | ∃ g,fits g s} t ∧ fits (fun x => (u x+l x)/2) t) := by
  classical
  intro fits
  let base : BoolCube n := fun _ => true
  have nb : (univ : Finset (BoolCube n)).Nonempty := ⟨base,mem_univ _⟩
  have lo x : ∃ y : BoolCube n,∀ z,f x y ≤ f x z := by
    obtain ⟨y,_,h⟩ := exists_min_image univ (f x) nb; exact ⟨y,fun z => h z (mem_univ _)⟩
  have hi x : ∃ y : BoolCube n,∀ z,f x z ≤ f x y := by
    obtain ⟨y,_,h⟩ := exists_max_image univ (f x) nb; exact ⟨y,fun z => h z (mem_univ _)⟩
  choose yl lower using lo; choose yu upper using hi
  let l := fun x => f x (yl x); let u := fun x => f x (yu x)
  obtain ⟨a,_,width⟩ := exists_max_image univ (fun x => u x-l x)
    (show (univ : Finset (BoolCube m)).Nonempty from ⟨fun _ => true,mem_univ _⟩)
  have char g t : fits g t ↔ ∀ x,g x ∈ Set.Icc (u x-t) (l x+t) := by
    constructor
    · intro fit x; have e := (abs_le.mp (fit x (yu x))).2; have v := (abs_le.mp (fit x (yl x))).1
      constructor <;> dsimp only [l,u] <;> linarith
    · intro bounds x y; obtain ⟨e,v⟩ := bounds x; apply abs_le.mpr
      dsimp only [l,u] at e v; constructor <;> linarith only [e,v,lower x y,upper x y]
  let t := (u a-l a)/2; let mid := fun x => (u x+l x)/2
  have attain : fits mid t := by
    apply (char ..).mpr; intro x; have e := width x (mem_univ _); dsimp only [t,mid]
    constructor <;> linarith only [e]
  refine ⟨l,u,fun x => ⟨⟨⟨yl x,rfl⟩,?_⟩,⟨⟨yu x,rfl⟩,?_⟩⟩,a,
    fun x => width x (mem_univ _),char,⟨⟨mid,attain⟩,?_⟩,attain⟩
  · rintro _ ⟨y,rfl⟩; exact lower x y
  · rintro _ ⟨y,rfl⟩; exact upper x y
  · rintro s ⟨g,ok⟩; obtain ⟨le,ge⟩ := (char g s).mp ok a; linarith only [le,ge]

end BooleanCube
