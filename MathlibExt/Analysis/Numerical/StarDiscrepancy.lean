/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! # Finite-sample star discrepancy

For a nonempty finite sample in the unit cube, compare its empirical fraction in each
half-open anchored box with that box's volume. The supremum of the absolute discrepancies
is in `[0, 1]`. Sample indices count repeated points separately.

Source: H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM,
1992, §2.1, equation (2.4) and Definition 2.1, p. 14.
-/

@[expose] public section

open Finset

namespace MathlibExt.Analysis.StarDiscrepancy

variable {ι κ : Type*}

/-- The half-open anchored box `[0, a)` in the cube. The cube type provides the lower
bound zero, and membership requires a strict upper bound in every coordinate. -/
def anchoredBox (a : ι → unitInterval) : Set (ι → unitInterval) :=
  {x | ∀ i, (x i : ℝ) < (a i : ℝ)}

variable [Fintype ι] [Fintype κ]

open Classical in
/-- Local star discrepancy: the fraction of sample indices in `[0, a)` minus the product
of the corner coordinates, which is the volume of the box. -/
noncomputable def localDiscrepancy [Nonempty κ]
    (x : κ → ι → unitInterval) (a : ι → unitInterval) : ℝ :=
  ((univ.filter fun j => x j ∈ anchoredBox a).card : ℝ) / Fintype.card κ -
    ∏ i, (a i : ℝ)

/-- Star discrepancy of a nonempty indexed sample: the supremum of the absolute local
discrepancies over corners in the closed unit cube. Corners, unlike the boxes they index,
may include their upper endpoints. The formula also allows zero dimensions: the empty
product is one and the unique box contains every sample point, so the discrepancy is zero. -/
noncomputable def starDiscrepancy [Nonempty κ] (x : κ → ι → unitInterval) : ℝ :=
  sSup (Set.range fun a => |localDiscrepancy x a|)

variable [Nonempty κ]

private theorem abs_localDiscrepancy_le_one (x : κ → ι → unitInterval) (a : ι → unitInterval) :
    |localDiscrepancy x a| ≤ 1 := by
  classical
  let C := univ.filter fun j => x j ∈ anchoredBox a
  let p : ℝ := (C.card : ℝ) / Fintype.card κ
  let v : ℝ := ∏ i, (a i : ℝ)
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hn.le
  have hp1 : p ≤ 1 := by
    apply (div_le_iff₀ hn).2
    rw [one_mul]
    exact_mod_cast (show C.card ≤ Fintype.card κ from
      (card_filter_le univ _).trans_eq card_univ)
  have hv0 : 0 ≤ v := prod_nonneg fun i _ => (a i).property.1
  have hv1 : v ≤ 1 := prod_le_one₀ (fun i _ => (a i).property.1) fun i _ => (a i).property.2
  change |p - v| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem discrepancy_bddAbove (x : κ → ι → unitInterval) :
    BddAbove (Set.range fun a => |localDiscrepancy x a|) :=
  ⟨1, by rintro _ ⟨a, rfl⟩; exact abs_localDiscrepancy_le_one x a⟩

/-- Every absolute local discrepancy is bounded by the star discrepancy. -/
theorem abs_localDiscrepancy_le_star (x : κ → ι → unitInterval) (a : ι → unitInterval) :
    |localDiscrepancy x a| ≤ starDiscrepancy x :=
  le_csSup (discrepancy_bddAbove x) ⟨a, rfl⟩

/-- Star discrepancy belongs to `[0, 1]` for every nonempty finite sample. -/
theorem starDiscrepancy_mem_Icc (x : κ → ι → unitInterval) :
    starDiscrepancy x ∈ Set.Icc (0 : ℝ) 1 := by
  let a₀ : ι → unitInterval := fun _ => ⟨0, le_rfl, zero_le_one⟩
  refine ⟨(abs_nonneg _).trans (abs_localDiscrepancy_le_star x a₀), ?_⟩
  apply csSup_le ⟨_, ⟨a₀, rfl⟩⟩
  rintro _ ⟨a, rfl⟩
  exact abs_localDiscrepancy_le_one x a

end MathlibExt.Analysis.StarDiscrepancy
