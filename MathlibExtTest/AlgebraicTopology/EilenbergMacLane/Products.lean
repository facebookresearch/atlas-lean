/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.EilenbergMacLane.Products

noncomputable section

open MetaMathlibExt Function
open MetaMathlibExt.IsEilenbergMaclaneSpace

private abbrev T := ℕ → AddCircle (1 : ℝ)

-- The full product contains the all-ones integer vector of infinite support.
-- Use the degree-one part of the K-space property to obtain an actual homotopy class.
example (x : T) : ∃ (e : HomotopyGroup.Pi 1 T x ≃* (ℕ → Multiplicative ℤ))
    (a : HomotopyGroup.Pi 1 T x), (∀ i, Multiplicative.toAdd (e a i) = 1) ∧
      Set.Infinite {i | e a i ≠ 1} := by
  let e : HomotopyGroup.Pi 1 T x ≃* (ℕ → Multiplicative ℤ) := ((unitTorus ℕ).2 x).1.some
  let v := fun _ : ℕ ↦ Multiplicative.ofAdd (1 : ℤ)
  refine ⟨e, e.symm v, ?_⟩
  rw [e.apply_symm_apply]
  refine ⟨fun _ ↦ rfl, ?_⟩
  have h : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by decide
  rw [show {i : ℕ | v i ≠ 1} = Set.univ from Set.eq_univ_of_forall (fun _ ↦ h)]
  exact Set.infinite_univ

-- The obstruction excludes every simply connected cover, not only coordinate reduction.
example : IsEilenbergMaclaneSpace T (ℕ → Multiplicative ℤ) 1 ∧
    ¬ (∃ (E : Type) (_ : TopologicalSpace E) (p : E → T),
      SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Surjective p) :=
  ⟨unitTorus ℕ, fun h ↦ Infinite.not_finite (α := ℕ) ((unitTorus_cover_iff ℕ).mp h)⟩

example : Surjective (Pi.map fun _ : ℕ ↦ ((↑) : ℝ → AddCircle (1 : ℝ))) ∧
    ¬ IsCoveringMap (Pi.map fun _ : ℕ ↦ ((↑) : ℝ → AddCircle (1 : ℝ))) := by
  constructor
  · exact Surjective.piMap (fun _ ↦ QuotientAddGroup.mk_surjective)
  · exact fun h ↦ Infinite.not_finite (α := ℕ) ((unitTorus_projection_iff ℕ).mp h)

-- A degree-two product still controls path components and the fundamental group.
example {A B G H : Type} [TopologicalSpace A] [TopologicalSpace B] [Group G] [Group H]
    (ha : IsEilenbergMaclaneSpace A G 2) (hb : IsEilenbergMaclaneSpace B H 2) (x : A × B) :
    Subsingleton (HomotopyGroup.Pi 0 (A × B) x) ∧ Subsingleton (FundamentalGroup (A × B) x) := by
  have off := ((prod 2 ha hb).2 x).2
  have : Subsingleton (HomotopyGroup.Pi 1 (A × B) x) := off 1 (by decide)
  exact ⟨off 0 (by decide), HomotopyGroup.pi1MulEquivFundamentalGroup.symm.injective.subsingleton⟩
