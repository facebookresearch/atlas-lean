/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.FiniteGenerationCriterion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# Tests for the finite generation criterion for ℓ-adic cohomology

For a profinite group and a prime ℓ, let the coefficients be a finitely generated
ℤ_[ℓ]-module with its ℓ-adic module topology and a jointly continuous linear group action.
The test characterizes finite generation of continuous cohomology in every degree by
finiteness of its quotient modulo ℓ².

## Main results

* `MathlibExtTest.RepresentationTheory.FiniteGenerationCriterion.finite_mod_prime_square_iff`
  derives the finite generation criterion using reduction modulo ℓ². It applies in every
  cohomological degree and exercises both directions of the criterion at a nonzero
  proper power of the coefficient prime.

Sources: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
electronic edition, version 2.3 (May 2020), Chapter II, §7, Corollary (2.7.9) and its proof,
p. 144, https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/;
J. Bellaïche, *An introduction to the conjecture of Bloch and Kato*, Clay Mathematics Institute
summer school (2009), §2.1.1, Lemma 2.2 and the proof of Lemma 2.3, p. 16,
http://virtualmath1.stanford.edu/~conrad/BSDseminar/refs/BKintro.pdf.
-/

open MathlibExt.RepresentationTheory.FiniteGenerationCriterion

namespace MathlibExtTest.RepresentationTheory.FiniteGenerationCriterion

private theorem finite_mod_prime_square_iff
    (G : ProfiniteGrp) (ℓ : ℕ) [Fact ℓ.Prime]
    (T : TopRep (PadicInt ℓ) G) [Module.Finite (PadicInt ℓ) T]
    (hTopology : (inferInstance : TopologicalSpace T) =
      (Ideal.span ({(ℓ : PadicInt ℓ)} : Set (PadicInt ℓ))).adicModuleTopology T)
    (hAction : Continuous (fun p : G × T => T.ρ p.1 p.2))
    (n : ℕ) :
    Module.Finite (PadicInt ℓ) (continuousCohomology n T) ↔
      Finite ((continuousCohomology n T) ⧸
        (Ideal.span ({(ℓ : PadicInt ℓ)} : Set (PadicInt ℓ))) ^ 2 •
          (⊤ : Submodule (PadicInt ℓ) (continuousCohomology n T))) := by
  let R := PadicInt ℓ
  let H := continuousCohomology n T
  let I : Ideal R := Ideal.span {(ℓ : R)}
  change Module.Finite R H ↔ Finite (H ⧸ I ^ 2 • (⊤ : Submodule R H))
  have hCriterion := finite_generation_criterion G ℓ T hTopology hAction n
  constructor
  · intro hH
    have : Finite (H ⧸ I • (⊤ : Submodule R H)) := hCriterion.mp hH
    let e : (R ⧸ I) ≃+* ZMod ℓ :=
      (Ideal.quotEquivOfEq (PadicInt.maximalIdeal_eq_span_p (p := ℓ)).symm).trans
        PadicInt.residueField
    have : Finite (R ⧸ I) := Finite.of_injective e e.injective
    have hI : I.FG := Submodule.fg_span_singleton _
    simpa only [pow_two, mul_smul] using
      Submodule.finite_quotient_smul I (Submodule.FG.smul hI hH.fg_top)
  · intro hSquare
    have hle : I ^ 2 • (⊤ : Submodule R H) ≤ I • (⊤ : Submodule R H) :=
      Submodule.smul_mono_left (Ideal.pow_le_self (by decide))
    have : Finite (H ⧸ I • (⊤ : Submodule R H)) :=
      Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
    exact hCriterion.mpr this

end MathlibExtTest.RepresentationTheory.FiniteGenerationCriterion
