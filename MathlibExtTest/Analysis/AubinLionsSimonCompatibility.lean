/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.AubinLionsSimonWanted

/-! # Compatibility check for both Aubin–Lions–Simon conclusions -/

open MeasureTheory WantedExt.Analysis.AubinLionsSimonWanted

example
    {X0 X X1 : Type*}
    [NormedAddCommGroup X0] [NormedSpace ℝ X0] [CompleteSpace X0]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup X1] [NormedSpace ℝ X1] [CompleteSpace X1]
    (i0 : X0 →L[ℝ] X) (i1 : X →L[ℝ] X1)
    (h0_compact : IsCompactOperator (i0 : X0 → X))
    (h0_inj : Function.Injective i0)
    (h1_inj : Function.Injective i1)
    (T : ℝ) (hT : 0 < T)
    (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (F : Set ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))))
    (D : ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))) →
      ↥(MeasureTheory.Lp X1 q (volume.restrict (Set.Ioo 0 T))))
    (hF_bdd : Bornology.IsBounded F)
    (hD : ∀ u ∈ F, HasDistributionalTimeDeriv i0 i1 T p q u (D u))
    (hD_bdd : Bornology.IsBounded (D '' F)) :
    (p < ⊤ → IsCompact (closure (ContinuousLinearMap.compLp i0 '' F))) ∧
    (p = ⊤ → 1 < q → ∃ toCont : ↥(MeasureTheory.Lp X0 p (volume.restrict (Set.Ioo 0 T))) →
      C(Set.Icc 0 T, X),
      (∀ u ∈ F, IsContinuousRepresentative i0 T p u (toCont u)) ∧
      IsCompact (closure (toCont '' F))) :=
  aubin_lions_simon i0 i1 h0_compact h0_inj h1_inj T hT p q F D hF_bdd hD hD_bdd
