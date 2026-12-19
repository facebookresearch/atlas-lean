/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CellECMViscoelastic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-!
# Tests for the viscoelastic cell–ECM model

`DomainsTest.Biology.CellECMViscoelastic.quadratic_time` and
`DomainsTest.Biology.CellECMViscoelastic.quadratic_time2` compute time derivatives of a
nonconstant quadratic field.

## Main results

`DomainsTest.Biology.CellECMViscoelastic.model_corollaries` derives the closed equation at `(1, 2)`
and periodicity of the third spatial derivatives, both fluxes, and the stresses under the shift
`x ↦ x + 3`, for a circle of length three and a time interval of length two. It evaluates the six
constitutive-law specializations on the quadratic field `t ^ 2 + x` with positive moduli and
viscosities, where only the Maxwell law holds at `(1, 2)`, and checks the endpoint-flux
counterexample.

Source: C. Villa, M. A. J. Chaplain, A. Gerisch, T. Lorenzi, "Mechanical models
of pattern and form in biological tissues: the role of stress–strain
constitutive equations", Bulletin of Mathematical Biology 83 (2021),
https://doi.org/10.1007/s11538-021-00912-5, Section 2.2, equations (1)–(9) and
Table 1; Section 3, equations (10)–(17); the model follows Murray, Oster and coworkers.
-/

open scoped ContDiff
open WantedExt.Biology.CellECMViscoelasticWanted

namespace DomainsTest.Biology.CellECMViscoelastic

private theorem quadratic_time (t x : ℝ) :
    timeDeriv (fun t x => t ^ 2 + x) t x = 2 * t := by
  have h := ((hasDerivAt_pow 2 t).add_const x).deriv
  exact h.trans (by simp)

private theorem quadratic_time2 (t x : ℝ) :
    timeDeriv2 (fun t x => t ^ 2 + x) t x = 2 := by
  unfold timeDeriv2
  simp_rw [quadratic_time]
  have h := ((hasDerivAt_id t).const_mul 2).deriv
  exact h.trans (by simp)

private theorem model_corollaries (n ρ u σm : ℝ → ℝ → ℝ)
    (hn : ContDiff ℝ ∞ (fun p : ℝ × ℝ => n p.1 p.2))
    (hρ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ρ p.1 p.2))
    (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hσm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => σm p.1 p.2))
    (hCell : ∀ t ∈ Set.Icc 0 2, ∀ x, timeDeriv n t x =
      spaceDeriv (cellFlux 2 3 n ρ u) t x + 4 * n t x * (1 - n t x))
    (hECM : ∀ t ∈ Set.Icc 0 2, ∀ x, timeDeriv ρ t x =
      -spaceDeriv (ecmFlux ρ u) t x)
    (hForce : ∀ t ∈ Set.Icc 0 2, ∀ x,
      spaceDeriv (fun t x => tractionStress 5 1 2 n ρ t x + σm t x) t x +
        ρ t x * tetherForce 7 u t x = 0)
    (hMatrix : ∀ t ∈ Set.Icc 0 2, ∀ x, viscoOp 1 2 3 σm t x =
      viscoOp 4 5 6 (spaceDeriv u) t x)
    (hnPer : ∀ t ∈ Set.Icc 0 2, Function.Periodic (n t) 3)
    (hρPer : ∀ t ∈ Set.Icc 0 2, Function.Periodic (ρ t) 3)
    (huPer : ∀ t ∈ Set.Icc 0 2, Function.Periodic (u t) 3)
    (hσmPer : ∀ t ∈ Set.Icc 0 2, Function.Periodic (σm t) 3) :
    (viscoOp 4 5 6 (spaceDeriv2 u) 1 2 -
      viscoOp 1 2 3 (fun t x => 7 * ρ t x * u t x -
        spaceDeriv (tractionStress 5 1 2 n ρ) t x) 1 2 = 0) ∧
    (spaceDerivN 3 n 1 5 = spaceDerivN 3 n 1 2 ∧
      spaceDerivN 3 ρ 1 5 = spaceDerivN 3 ρ 1 2 ∧
      spaceDerivN 3 u 1 5 = spaceDerivN 3 u 1 2) ∧
    (cellFlux 2 3 n ρ u 0 5 = cellFlux 2 3 n ρ u 0 2 ∧
      ecmFlux ρ u 2 5 = ecmFlux ρ u 2 2) ∧
    (tractionStress 5 1 2 n ρ 1 5 = tractionStress 5 1 2 n ρ 1 2 ∧
      tractionStress 5 1 2 n ρ 1 5 + σm 1 5 = tractionStress 5 1 2 n ρ 1 2 + σm 1 2) ∧
    (let f : ℝ → ℝ → ℝ := fun t x => t ^ 2 + x;
      (viscoOp 0 0 1 f 1 2 ≠ viscoOp 0 0 2 f 1 2) ∧
      (viscoOp 0 0 1 f 1 2 ≠ viscoOp 0 3 0 f 1 2) ∧
      (viscoOp 0 0 1 f 1 2 ≠ viscoOp 0 3 2 f 1 2) ∧
      (viscoOp 0 (1 / 2) (1 / 3) f 1 2 = viscoOp 0 1 0 f 1 2) ∧
      (viscoOp 0 (1 / 4) ((1 / 3) * (1 + 2 / 4)) f 1 2 ≠
        viscoOp 0 1 (2 / 3) f 1 2) ∧
      (viscoOp 0 (1 + 3 / 4) (2 / 4) f 1 2 ≠ viscoOp 3 2 0 f 1 2)) ∧
    (cellFlux 2 3 (fun _ _ => 1) (fun _ x => 1 + x * (1 - x))
      (fun _ _ => 0) 1 0 ≠
        cellFlux 2 3 (fun _ _ => 1) (fun _ x => 1 + x * (1 - x)) (fun _ _ => 0) 1 1) := by
  have hperiod : (4 - 1 : ℝ) = 3 := by norm_num
  have hshift : (2 + (4 - 1) : ℝ) = 5 := by norm_num
  obtain ⟨hc, hd, hf, hs, he, hv, hk, hm, hl, hj, hb⟩ :=
    cell_ecm_viscoelastic_model 1 2 3 4 5 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      2 3 4 5 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 1 4 (by norm_num) 2 (by norm_num)
      Set.univ isOpen_univ (Set.subset_univ _) n ρ u σm
      hn.contDiffOn hρ.contDiffOn hu.contDiffOn hσm.contDiffOn
      hCell hECM hForce hMatrix
      (by simpa only [hperiod] using hnPer) (by simpa only [hperiod] using hρPer)
      (by simpa only [hperiod] using huPer) (by simpa only [hperiod] using hσmPer)
  have ht : (1 : ℝ) ∈ Set.Icc 0 2 := by norm_num
  have hzero : (0 : ℝ) ∈ Set.Icc 0 2 := by norm_num
  have htwo : (2 : ℝ) ∈ Set.Icc 0 2 := by norm_num
  refine ⟨sub_eq_zero.mpr (hc 1 ht 2), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hshift] using
      And.intro ((hd 3 1 ht).1 2)
        (And.intro ((hd 3 1 ht).2.1 2) ((hd 3 1 ht).2.2 2))
  · simpa only [hshift] using And.intro ((hf 0 hzero).1 2) ((hf 2 htwo).2 2)
  · simpa only [hshift] using And.intro ((hs 1 ht).1 2) ((hs 1 ht).2 2)
  · dsimp only
    simp only [ne_eq, (he 2 (by norm_num)).2, (hv 3 (by norm_num)).2,
      (hk 2 3 (by norm_num) (by norm_num)).2.2,
      (hm 2 3 (by norm_num) (by norm_num)).2.2,
      (hl 2 4 3 (by norm_num) (by norm_num) (by norm_num)).2.2.2,
      (hj 2 3 4 (by norm_num) (by norm_num) (by norm_num)).2.2.2.2]
    norm_num [quadratic_time, quadratic_time2]
  · simpa only [cellFlux, spaceDeriv, spaceDerivN, timeDeriv, deriv_const,
      mul_zero, zero_sub, add_zero, one_mul, ne_eq, neg_inj] using (hb.2.2 1)

end DomainsTest.Biology.CellECMViscoelastic
