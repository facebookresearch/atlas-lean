/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
public import Mathlib.Order.WellFounded

/-!
# A common regular bound for a small cardinal family

Shrink the index type to the cardinal universe, then take the supremum of the
family together with aleph-zero and the index cardinality. Its successor is
regular and bounds every family member. The construction retains regularity,
an ordinal bottom, and the strict bounds for all members.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe v uS

namespace Cardinal.SmallFamilyRegularSourceRank

variable {S : Type uS} [Small.{v} S] (b : S → Cardinal.{v})

/-- An upper bound for the family, its index cardinality, and aleph-zero. -/
def upperBound : Cardinal.{v} :=
  max Cardinal.aleph0
    (max (Cardinal.mk (Shrink.{v} S))
      (⨆ s : Shrink.{v} S, b ((equivShrink.{v} S).symm s)))

/-- The successor of the common upper bound. -/
def cardinal : Cardinal.{v} := Order.succ (upperBound b)

/-- Each family member is at most the common upper bound. -/
theorem bound_le_upper (s : S) : b s ≤ upperBound b := by
  have h := le_ciSup
    (f := fun t : Shrink.{v} S => b ((equivShrink.{v} S).symm t))
    Cardinal.bddAbove_of_small ((equivShrink.{v} S) s)
  have h' : b s ≤ ⨆ t : Shrink.{v} S, b ((equivShrink.{v} S).symm t) := by
    simpa only [Equiv.symm_apply_apply] using h
  change b s ≤ max Cardinal.aleph0
    (max (Cardinal.mk (Shrink.{v} S))
      (⨆ t : Shrink.{v} S, b ((equivShrink.{v} S).symm t)))
  exact h'.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Each family member is strictly below the constructed cardinal. -/
theorem bound_lt (s : S) : b s < cardinal b :=
  (bound_le_upper b s).trans_lt (Order.lt_succ (upperBound b))

/-- The constructed successor cardinal is regular. -/
theorem regular : (cardinal b).IsRegular :=
  Cardinal.isRegular_succ (le_max_left _ _)

/-- The index type has cardinality less than the constructed cardinal. -/
theorem labels_lt : HasCardinalLT S (cardinal b) := by
  have h : HasCardinalLT (Shrink.{v} S) (cardinal b) := by
    apply (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt
      (Order.lt_succ (upperBound b))
  exact h.of_injective (equivShrink.{v} S) (equivShrink.{v} S).injective

/-- A common regular bound with an ordinal bottom and bounds for every family member. -/
structure Rank where
  cardinal : Cardinal.{v}
  regular : Fact cardinal.IsRegular
  orderBot : OrderBot cardinal.ord.ToType
  labels_lt : HasCardinalLT S cardinal
  bound_lt (s : S) : b s < cardinal

/-- Construct a regular bound from the family's supremum and index cardinality. -/
def rank : Rank b := by
  let h := regular b
  letI : Nonempty (cardinal b).ord.ToType := Cardinal.nonempty_ord_toType h.ne_zero
  exact
    { cardinal := cardinal b
      regular := ⟨h⟩
      orderBot := WellFoundedLT.toOrderBot (cardinal b).ord.ToType
      labels_lt := labels_lt b
      bound_lt := bound_lt b }

/-- The record has the successor of the common upper bound as its cardinal. -/
theorem rank_cardinal : (rank b).cardinal = cardinal b := rfl

end Cardinal.SmallFamilyRegularSourceRank
