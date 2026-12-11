/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset

/-- **The worst comparable-pair violation prices weighted uniform monotone approximation.**
Represent a bit string by its set of ones. At radius $t\ge0$ the prediction at $x$ may lie
between $f_x-t a_x$ and $f_x+t b_x$, with positive allowances on both sides. The least
feasible radius is the largest $(f_x-f_y)/(a_x+b_y)$ over $x\subseteq y$. At each feasible
radius there is a smallest monotone fit, the maximum lower bound below the site, and a
largest one, the minimum upper bound above the site. Both envelopes include the site itself.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.8, p. 45, specifies the coordinate order behind
monotonicity. The optimal weighted uniform error for real tables, with separate upper and lower
allowances, and the two extremal monotone fitting envelopes are proved here. -/
theorem cube_weighted_isotonic_envelope {n : ℕ} (f a b : Finset (Fin n) → ℝ)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) :
    let sites := Finset (Fin n)
    let fits := fun t (g : sites → ℝ) => Monotone g ∧ ∀ x,g x∈Set.Icc (f x-t*a x) (f x+t*b x)
    let gap := fun x y => (f x-f y)/(a x+b y)
    ∃ T : ℝ,IsGreatest {v | ∃ x y : sites,x⊆y ∧ v=gap x y} T ∧
      IsLeast {t | 0≤t ∧ ∃ g,fits t g} T ∧ ∀ t : ℝ, T≤t →
        ∃ L U : sites → ℝ, fits t L ∧ fits t U ∧
          (∀ x, IsGreatest {v | ∃ z : sites,z⊆x ∧ v=f z-t*a z} (L x) ∧
            IsLeast {v | ∃ z : sites,x⊆z ∧ v=f z+t*b z} (U x)) ∧
          ∀ g,fits t g ↔ Monotone g ∧ ∀ x,g x∈Set.Icc (L x) (U x) := by
  classical
  intro sites fits gap
  let P := univ.filter (fun e : sites × sites => e.1⊆e.2)
  obtain ⟨e,he,mx⟩ := exists_max_image P (fun e => gap e.1 e.2) ⟨(∅,∅),by simp [P]⟩
  let T := gap e.1 e.2
  have top x y (le : x⊆y) : gap x y≤T := mx (x,y) (mem_filter.mpr ⟨mem_univ _,le⟩)
  have nn : 0≤T := by simpa [gap] using top ∅ ∅ Subset.rfl
  have lower t g (valid : fits t g) : T≤t := by
    have pair := (mem_filter.mp he).2
    apply (div_le_iff₀ (add_pos (pa _) (pb _))).mpr
    linarith only [(valid.2 e.1).1,(valid.2 e.2).2,valid.1 pair]
  have envelope t (th : T≤t) : ∃ L U : sites → ℝ, fits t L ∧ fits t U ∧
      (∀ x, IsGreatest {v | ∃ z : sites,z⊆x ∧ v=f z-t*a z} (L x) ∧
        IsLeast {v | ∃ z : sites,x⊆z ∧ v=f z+t*b z} (U x)) ∧
      ∀ g,fits t g ↔ Monotone g ∧ ∀ x,g x∈Set.Icc (L x) (U x) := by
    have pair x y (le : x⊆y) : f x-t*a x≤f y+t*b y := by
      have z := (div_le_iff₀ (add_pos (pa x) (pb y))).mp ((top x y le).trans th); linarith only [z]
    have left (x : sites) := exists_max_image (univ.filter (fun z : sites => z⊆x))
      (fun z => f z-t*a z) (show (univ.filter (fun z : sites => z⊆x)).Nonempty from ⟨x,by simp⟩)
    have right (x : sites) := exists_min_image (univ.filter (fun z : sites => x⊆z))
      (fun z => f z+t*b z) (show (univ.filter (fun z : sites => x⊆z)).Nonempty from ⟨x,by simp⟩)
    choose l lm ml using left; choose u um mu using right
    let L := fun x => f (l x)-t*a (l x); let U := fun x => f (u x)+t*b (u x)
    have down x := (mem_filter.mp (lm x)).2; have up x := (mem_filter.mp (um x)).2
    have leftLe x z (le : z⊆x) : f z-t*a z≤L x := ml x z (mem_filter.mpr ⟨mem_univ _,le⟩)
    have rightLe x z (le : x⊆z) : U x≤f z+t*b z := mu x z (mem_filter.mpr ⟨mem_univ _,le⟩)
    have selfL x := leftLe x x Subset.rfl; have selfU x := rightLe x x Subset.rfl
    refine ⟨L,U,⟨fun x y le => leftLe y _ ((down x).trans le),fun x => ⟨selfL x,pair _ _ (down x)⟩⟩,
      ⟨fun x y le => rightLe x _ (le.trans (up y)),fun x => ⟨pair _ _ (up x),selfU x⟩⟩,?_,?_⟩
    · intro x; exact ⟨⟨⟨l x,down x,rfl⟩,fun v ⟨z,le,eq⟩ => eq ▸ leftLe x z le⟩,
        ⟨⟨u x,up x,rfl⟩,fun v ⟨z,le,eq⟩ => eq ▸ rightLe x z le⟩⟩
    · intro g; constructor
      · rintro ⟨mon,bd⟩
        exact ⟨mon,fun x => ⟨((bd _).1).trans (mon (down x)),(mon (up x)).trans (bd _).2⟩⟩
      · rintro ⟨mon,bd⟩; exact ⟨mon,fun x => ⟨(selfL x).trans (bd x).1,((bd x).2).trans (selfU x)⟩⟩
  obtain ⟨L,_,fit,_,_,_⟩ := envelope T le_rfl
  exact ⟨T,⟨⟨e.1,e.2,(mem_filter.mp he).2,rfl⟩,fun v ⟨x,y,le,eq⟩ => eq ▸ top x y le⟩,
    ⟨⟨nn,L,fit⟩,fun t ⟨_,g,h⟩ => lower t g h⟩,envelope⟩

end BooleanCube
