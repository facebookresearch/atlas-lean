/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

public section

/-!
# Stationary sets of ordinals of fixed cofinality

Inside a club below an ordinal `δ`, take its first `κ.ord` many members in increasing order.
If `κ < δ.cof`, their supremum stays below `δ` and lies in the club. If `κ` is regular, the
strictly increasing enumeration shows that the supremum has cofinality `κ`.

## References

* J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 23, Proposition 23.8 (p. 417),
  <https://euclid.colorado.edu/~monkd/full.pdf>.
-/

namespace Ordinal

open Cardinal Set

universe u

/-- If `κ` is an infinite regular cardinal below the cofinality of `δ`, the ordinals below `δ`
of cofinality `κ` form a stationary set. Here stationarity is in the well-order of the ordinals
strictly below `δ`, which need not itself be the order of a regular cardinal. -/
theorem isStationary_setOfPred_cof_eq {δ : Ordinal.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hkδ : κ < δ.cof) :
    IsStationary {b : Iio δ | (b : Ordinal).cof = κ} := by
  intro C hC
  have hcard : Cardinal.lift.{u + 1} κ ≤ #C := calc
    _ ≤ Cardinal.lift.{u + 1} δ.cof := Cardinal.lift_le.mpr hkδ.le
    _ = Order.cof (Iio δ) := by rw [Ordinal.cof_Iio, Ordinal.lift_cof]
    _ ≤ _ := Order.cof_le hC.isCofinal
  have hOrd : Ordinal.lift.{u + 1} κ.ord ≤ typeLT C := by
    rw [Cardinal.lift_ord, Cardinal.ord_le, Ordinal.card_type]
    exact hcard
  let e (i : κ.ord.ToType) : Iio (typeLT C) :=
    ⟨Ordinal.lift i.toOrd.val, (Ordinal.lift_lt.mpr i.toOrd.property).trans_le hOrd⟩
  let g (i : κ.ord.ToType) : C := Ordinal.enum (· < ·) (e i)
  let f (i : κ.ord.ToType) : Ordinal.{u} := (g i : Iio δ).val
  have hf : StrictMono f := by
    intro i j hij
    change g i < g j
    apply Ordinal.enum_lt_enum.mpr
    change Ordinal.lift i.toOrd.val < Ordinal.lift j.toOrd.val
    exact Ordinal.lift_lt.mpr (Ordinal.ToType.mk.symm.strictMono hij)
  have hlt : (⨆ i, f i) < δ :=
    Ordinal.iSup_lt_of_lt_cof (by simpa only [Cardinal.mk_ord_toType] using hkδ)
      fun i => (g i : Iio δ).property
  let b : Iio δ := ⟨⨆ i, f i, hlt⟩
  have : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.mpr hκ.ord_pos.ne'
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have hLUB : IsLUB (Set.range (fun i => (g i : Iio δ))) b := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact Ordinal.le_iSup f i
    · intro a ha
      exact Ordinal.iSup_le fun i => ha (Set.mem_range_self i)
  have hRange : Set.range (fun i => (g i : Iio δ)) ⊆ C := by
    rintro _ ⟨i, rfl⟩
    exact (g i).property
  refine ⟨b, ?_, hC.isLUB_mem hRange (Set.range_nonempty _) hLUB⟩
  change cof (⨆ i, f i) = κ
  rw [Ordinal.cof_iSup hf, Ordinal.cof_toType, hκ.cof_ord]

/-- Below any ordinal, the sets of ordinals of two different cofinalities are disjoint. -/
theorem disjoint_setOfPred_cof_eq {δ : Ordinal.{u}} {κ μ : Cardinal.{u}} (hne : κ ≠ μ) :
    Disjoint {b : Iio δ | (b : Ordinal).cof = κ} {b : Iio δ | (b : Ordinal).cof = μ} :=
  Set.disjoint_left.mpr fun _ ha hb => hne (Eq.trans (Eq.symm ha) hb)

end Ordinal

end
