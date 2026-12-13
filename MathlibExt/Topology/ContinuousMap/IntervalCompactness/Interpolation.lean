/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Finite interval-valued data on an arbitrary topological space
-/

public noncomputable section
open Set Function Topology
open scoped unitInterval
namespace ContinuousMap.IntervalCompactness
variable {X : Type*} [TopologicalSpace X]

lemma indistinguishable (x y : X) : stoneCechUnit x = stoneCechUnit y ↔
    ∀ g : C(X, I), g x = g y := by
  constructor
  · intro h g; exact eq_if_stoneCechUnit_eq g.continuous h
  · contrapose!; intro h
    obtain ⟨g,hg,ne⟩ := separatesPoints_continuous_of_t35Space_Icc (X := StoneCech X) h
    exact ⟨⟨g ∘ stoneCechUnit, hg.comp continuous_stoneCechUnit⟩,ne⟩

/-- **Finite interval-valued data extend exactly when functionally indistinguishable points agree.**
On a finite subset of any topological space, prescribed values in $[0,1]$ extend to a continuous
map on the entire space if and only if the data agree on any two sample points not distinguished
by continuous interval-valued maps. Equivalently these points have the same Stone–Čech image.

Source: Derived here for the mapping-space compactness question posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.11x, printed p. 136. -/
theorem interpolate (F : Finset X) (v : X → I) : (∃ g : C(X, I), EqOn g v F) ↔
    ∀ x ∈ F, ∀ y ∈ F, stoneCechUnit x = stoneCechUnit y → v x = v y := by
  classical
  constructor
  · rintro ⟨g,hg⟩ x hx y hy e
    exact (hg hx).symm.trans (((indistinguishable x y).mp e g).trans (hg hy))
  · intro h
    let S := stoneCechUnit '' (F : Set X)
    have hS : S.Finite := F.finite_toSet.image _
    have : Finite S := hS.to_subtype
    let u : F → S := fun x => ⟨stoneCechUnit x.val,mem_image_of_mem _ x.property⟩
    let w : F → I := fun x => v x.val
    have hw : FactorsThrough w u := fun x y e =>
      h x.val x.property y.val y.property (congrArg Subtype.val e)
    let z := Function.extend u w (fun _ => (0 : I))
    let a : C(S, ℝ) := ⟨fun x => (z x : ℝ), continuous_of_discreteTopology⟩
    obtain ⟨b,hb,ha⟩ := a.exists_restrict_eq_forall_mem_of_closed (fun x => (z x).property)
      (show (Icc (0 : ℝ) 1).Nonempty from ⟨0,by simp⟩) hS.isClosed
    refine ⟨⟨fun x => ⟨b (stoneCechUnit x),hb _⟩,
      (b.continuous.comp continuous_stoneCechUnit).subtype_mk _⟩,?_⟩
    intro x hx; apply Subtype.ext
    exact (DFunLike.congr_fun ha (u ⟨x,hx⟩)).trans (congrArg Subtype.val (hw.extend_apply _ ⟨x,hx⟩))

end ContinuousMap.IntervalCompactness
