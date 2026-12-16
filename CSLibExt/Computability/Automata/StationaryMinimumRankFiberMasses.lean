/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Stationary mass on the fibers of a minimum-image word -/

@[expose] public section
namespace RankMass
open Finset

/-- **A set is synchronizable if one input word sends every member to the same state.**
The witness word and its terminal state may depend on the set.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. The subset test is local. Defined here. -/
def Sync {Q A : Type*} (d : Q → A → Q) (S : Finset Q) :=
  ∃ w : List A,∃ q,∀ x ∈ S,w.foldl d x=q

/-- **Every occupied fiber of a minimum-rank word has the maximum synchronizable mass.**
For a finite automaton over a finite alphabet, suppose all letters have positive probability, and
their weighted preimages preserve
a normalized state law on average. Then every word preimage of a heaviest collapsible
set is again heaviest. Strong connectivity lets each surviving endpoint reach such
a set. Two endpoints cannot enter it together, since a further word would then lower
the rank. Consequently the minimum-rank fibers all carry the same mass.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word transitions. The weighted extremality and fiber law are local. Proved here. -/
theorem fibers {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] (d : Q → A → Q)
    (m : Q → ℚ) (p : A → ℚ) (pm : ∀ x, 0 ≤ m x) (total : (∑ x, m x) = 1)
    (pos : ∀ a, 0 < p a) (norm : (∑ a, p a) = 1)
    (stat : ∀ S : Finset Q,(∑ a,p a*∑ x ∈ univ.filter (fun x => d x a ∈ S),m x)=∑ x ∈ S,m x)
    (conn : ∀ x y, ∃ w : List A, w.foldl d x = y) (v : List A)
    (min' : ∀ w : List A, (univ.image (fun x => v.foldl d x)).card ≤
      (univ.image (fun x => w.foldl d x)).card) :
    let mass := fun S : Finset Q => ∑ x ∈ S,m x
    let pre := fun (w : List A) (S : Finset Q) => univ.filter (fun x => w.foldl d x ∈ S)
    let image := univ.image (fun x => v.foldl d x)
    ∃ S : Finset Q,Sync d S ∧ IsGreatest {b | ∃ T,Sync d T ∧ mass T=b} (mass S) ∧
      (∀ w,mass (pre w S)=mass S) ∧ (∀ y ∈ image,mass (pre v {y})=mass S) ∧
      (image.card:ℚ)*mass S=1 := by
  classical
  intro mass pre image
  have qne : Nonempty Q := by by_contra! h; have := total; simp at this
  let o := Classical.choice qne; let U := (univ : Finset (Finset Q)).filter (Sync d)
  have singleton x : Sync d {x} := ⟨[],x,by simp⟩
  have member T : T ∈ U ↔ Sync d T := by simp [U]
  obtain ⟨S,sm,big⟩ := exists_max_image U mass ⟨{o},(member _).2 (singleton o)⟩
  have stable {T} (sync : Sync d T) w : Sync d (pre w T) := by
    obtain ⟨u,y,h⟩ := sync; refine ⟨w++u,y,?_⟩; intro x xm; rw [List.foldl_append]
    exact h _ (mem_filter.mp xm).2
  have letter T (sync : Sync d T) (eq : mass T=mass S) a : mass (pre [a] T)=mass S := by
    have le b : mass (pre [b] T) ≤ mass S := big _ ((member _).2 (stable sync _))
    have sum : (∑ b,p b*mass (pre [b] T))=∑ b,p b*mass S := by
      rw [←sum_mul,norm,one_mul,←eq]; exact stat T
    have one b (_ : b ∈ univ) := mul_le_mul_of_nonneg_left (le b) (pos b).le
    have at' := (sum_eq_sum_iff_of_le one).1 sum a (mem_univ _)
    exact mul_left_cancel₀ (pos a).ne' at'
  have memPre w T x : x ∈ pre w T ↔ w.foldl d x ∈ T :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have pulled w : mass (pre w S)=mass S := by
    induction w with
    | nil => exact congrArg mass (by ext x; exact memPre [] S x)
    | cons a w ih =>
      have eq : pre (a::w) S=pre [a] (pre w S) := by
        ext x; rw [memPre,memPre]; exact (memPre w S (d x a)).symm
      rw [eq]; exact letter _ (stable ((member _).1 sm) _) ih a
  have non : S.Nonempty := by
    by_contra! empty; have z : mass S=0 := by simp [mass,empty]
    have zero x : m x=0 := by
      have h := big {x} ((member _).2 (singleton x))
      simp only [mass,empty,sum_empty,sum_singleton] at h
      exact le_antisymm h (pm x)
    simp [zero] at total
  have inj (w : List A) : Set.InjOn (fun x => w.foldl d x) ↑image := by
    apply card_image_iff.mp; apply le_antisymm card_image_le
    have h := min' (v++w); dsimp only [image]; rw [image_image]
    simpa only [List.foldl_append,Function.comp_def] using h
  have fiber y (ym : y ∈ image) : mass (pre v {y})=mass S := by
    obtain ⟨s,ss⟩ := non; obtain ⟨w,hit⟩ := conn y s; obtain ⟨t,z,h⟩ := (member _).1 sm
    have eq : pre (v++w) S=pre v {y} := by
      ext x; simp only [pre,mem_filter,mem_univ,true_and,List.foldl_append,mem_singleton]
      constructor
      · intro m; apply inj (w++t) (mem_image_of_mem _ (mem_univ x)) ym
        dsimp only; rw [List.foldl_append,List.foldl_append,hit,h _ m,h _ ss]
      · intro e; rwa [e,hit]
    rw [←eq]; exact pulled _
  refine ⟨S,(member _).1 sm,⟨⟨S,(member _).1 sm,rfl⟩,by
    rintro b ⟨T,m,rfl⟩; exact big T ((member _).2 m)⟩,
    pulled,fiber,?_⟩
  have h := sum_fiberwise_of_maps_to (s:=univ) (t:=image) (g:=fun x => v.foldl d x)
    (fun x _ => mem_image_of_mem _ (mem_univ x)) m
  have each y (ym : y ∈ image) : (∑ x ∈ univ.filter (fun x => v.foldl d x=y),m x)=mass S := by
    simpa only [mass,pre,mem_singleton] using fiber y ym
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,total] at h; exact h

end RankMass
