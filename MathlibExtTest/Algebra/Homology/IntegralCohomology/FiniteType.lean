/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.IntegralCohomology.FiniteType
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Projective

noncomputable section

open CategoryTheory Limits AddCommGrpCat HomologicalComplex Opposite
open HomologicalComplex.IntegralCohomology

private abbrev M := of (ZMod 2 × ZMod 6)
private instance : EnoughProjectives AddCommGrpCat.{0} :=
  ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).asEquivalence.enoughProjectives_iff).mp inferInstance

private abbrev P := ProjectiveResolution.of M
private abbrev C := (homCochainComplexFunctor AddCommGrpCat (of ℤ)).obj (op P.complex)

private def h₀ : P.complex.homology 0 ≃+ M :=
  (isoOfQuasiIsoAt P.π 0 ≪≫ singleObjHomologySelfIso (.down ℕ) 0 M).addCommGroupIsoToAddEquiv

private instance : Module.Finite ℤ (P.complex.homology 0) :=
  Module.Finite.equiv h₀.symm.toIntLinearEquiv

-- The torsion in H¹ of a projective resolution of Z/2 × Z/6 has two invariant factors.
-- In particular, counting twelve elements here does not replace the group calculation.
private def firstTorsion : AddCommGroup.torsion (C.homology 1) ≃+ (ZMod 2 × ZMod 6) := by
  let t := AddCommGroup.torsion (P.complex.homology 0)
  have h : t.map h₀.toAddMonoidHom = ⊤ := h₀.map_torsion.trans
    (AddCommGroup.torsion_eq_top_iff.mpr isAddTorsion_of_finite)
  exact (torsionShift P.complex 0).trans
    ((h₀.addSubgroupMap t).trans ((AddEquiv.addSubgroupCongr h).trans AddSubgroup.topEquiv))

example : Nat.card (AddCommGroup.torsion (C.homology 1)) = 12 := by
  rw [Nat.card_congr firstTorsion.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

example (x : AddCommGroup.torsion (C.homology 1)) : 6 • x = 0 := by
  apply firstTorsion.injective
  rw [map_nsmul, map_zero]
  apply Prod.ext
  · change 6 • (firstTorsion x).1 = 0
    rw [nsmul_eq_mul, show ((6 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  · change 6 • (firstTorsion x).2 = 0
    rw [nsmul_eq_mul, show ((6 : ℕ) : ZMod 6) = 0 by decide, zero_mul]

-- Positive integral cohomology above this resolution has no free part in degree one.
example : Subsingleton (C.homology 1 ⧸ AddCommGroup.torsion (C.homology 1)) := by
  let h := (P.complex.exactAt_iff_isZero_homology 1).mp (P.complex_exactAt_succ 0)
  have : Subsingleton (P.complex.homology 1 ⟶ of ℤ) := ⟨h.eq_of_src⟩
  exact (evaluationModTorsion P.complex 0).injective.subsingleton

-- One nonzero value on a cycle rules out torsion, without finite generation in that degree.
example (K : ChainComplex AddCommGrpCat.{0} ℕ) [∀ i, Projective (K.X i)] (n : ℕ)
    [Module.Finite ℤ (K.homology n)]
    (z : ((homCochainComplexFunctor _ (of ℤ)).obj (op K)).cycles (n + 1))
    (x : K.cycles (n + 1))
    (h : (show K.X (n + 1) ⟶ of ℤ from
      ((homCochainComplexFunctor _ (of ℤ)).obj (op K)).iCycles (n + 1) z) (K.iCycles _ x) ≠ 0) :
    ((homCochainComplexFunctor _ (of ℤ)).obj (op K)).homologyπ (n + 1) z ∉
      AddCommGroup.torsion (((homCochainComplexFunctor _ (of ℤ)).obj (op K)).homology (n + 1)) := by
  intro ht
  have hz := (QuotientAddGroup.eq_zero_iff _).mpr ht
  apply h
  rw [← evaluationModTorsion_apply K n z x, hz, map_zero]
  rfl

-- H₀ of this resolution is finite, so its integral dual, hence H⁰, vanishes.
example : Subsingleton (C.homology 0) := by
  have : Finite (P.complex.homology 0) := Finite.of_equiv _ h₀.symm.toEquiv
  have h : AddCommGroup.torsion (P.complex.homology 0) = ⊤ :=
    AddCommGroup.torsion_eq_top_iff.mpr isAddTorsion_of_finite
  have : Subsingleton (P.complex.homology 0 ⧸ (⊤ : AddSubgroup _)) :=
    QuotientAddGroup.subsingleton_quotient_top
  exact ((decompositionZero P.complex).trans
    (QuotientAddGroup.quotientAddEquivOfEq h)).injective.subsingleton
