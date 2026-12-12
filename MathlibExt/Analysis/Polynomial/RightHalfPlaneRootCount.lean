/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Polynomial
import MathlibExt.Analysis.Complex.RoucheCurve

/-! # Comparing right-half-plane polynomial root counts -/

@[expose] public section

namespace Polynomial

open Set Metric

/-- The number of roots of a complex polynomial `p` with strictly positive real part, counted
with algebraic multiplicity. For the zero polynomial every `rootMultiplicity` is zero, so this
count is zero as well.

Sources: Schittler, Jouini, Allgöwer and Waldherr, arXiv:1312.7250v2, equations (4) and (9)
for characteristic polynomials. -/
noncomputable def rightHalfPlaneRootCount (p : ℂ[X]) : ℕ :=
  ∑ᶠ z ∈ {w : ℂ | 0 < w.re}, p.rootMultiplicity z

/-- A polynomial boundary test for comparing `p` to `q`. There must be a polynomial `d` with no
zeros in the closed right half-plane and a real radius `R` at least the Cauchy bounds of both
`p*d` and `q`. Everywhere on the boundary of `{Re z > 0, |z| < R}`, the modulus of `p*d - q`
must be strictly less than that of `p*d`. The factor `d` allows different polynomial degrees.

Sources: Schittler, Jouini, Allgöwer and Waldherr, arXiv:1312.7250v2, Section 4, winding-number
comparison following equation (31); this bounded polynomial criterion is derived here. -/
def HasRightHalfPlaneRoucheBound (p q : ℂ[X]) : Prop :=
  ∃ d : ℂ[X], (∀ z : ℂ, 0 ≤ z.re → d.eval z ≠ 0) ∧ ∃ R : ℝ,
    ((p * d).cauchyBound : ℝ) ≤ R ∧ (q.cauchyBound : ℝ) ≤ R ∧
    ∀ z ∈ frontier ({w : ℂ | 0 < w.re} ∩ ball 0 R),
      ‖(p * d).eval z - q.eval z‖ < ‖(p * d).eval z‖

private theorem analyticOrderNatAt_eval_eq (p : ℂ[X]) (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun w => p.eval w) z = p.rootMultiplicity z := by
  obtain ⟨g, hg, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  have han := AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p z (mem_univ z)
  have ho := han.analyticOrderAt_eq_natCast (n := p.rootMultiplicity z) |>.2
    ⟨fun w => g.eval w, AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) g z (mem_univ z),
      fun he => hn (dvd_iff_isRoot.mpr he), Filter.Eventually.of_forall fun w => by
        simpa [smul_eq_mul] using congrArg (eval w) hg⟩
  simp [analyticOrderNatAt, ho]

private theorem count_eq_on_halfDisk {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ}
    (hR : (p.cauchyBound : ℝ) ≤ R) :
    p.rightHalfPlaneRootCount = ∑ᶠ z ∈ {w : ℂ | 0 < w.re} ∩ ball 0 R,
      analyticOrderNatAt (fun w => p.eval w) z := by
  classical
  rw [rightHalfPlaneRootCount, finsum_mem_def, finsum_mem_def]
  apply finsum_congr
  intro z
  by_cases hz : 0 < z.re
  · by_cases hr : z ∈ ball (0 : ℂ) R
    · simpa [Set.indicator, hz, hr] using (analyticOrderNatAt_eval_eq p hp z).symm
    · have hnr : ¬p.IsRoot z := fun h => hr (mem_ball_zero_iff.mpr
          (lt_of_lt_of_le (show ‖z‖ < (p.cauchyBound : ℝ) from h.norm_lt_cauchyBound hp) hR))
      simp [Set.indicator, hz, hr, rootMultiplicity_eq_zero hnr]
  · simp [Set.indicator, hz]

/-- If nonzero complex polynomials `p` and `q` pass `HasRightHalfPlaneRoucheBound` (a stable
padding factor, a common Cauchy radius, and strict relative error on the boundary of the right
half-disc), then their counts of open-right-half-plane roots, with multiplicities, agree.

Sources: Rouché's theorem for bounded open sets; Schittler, Jouini, Allgöwer and Waldherr,
arXiv:1312.7250v2, Section 4. The polynomial criterion is derived here. -/
theorem rightHalfPlaneRootCount_eq_of_roucheBound {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : HasRightHalfPlaneRoucheBound p q) :
    p.rightHalfPlaneRootCount = q.rightHalfPlaneRootCount := by
  obtain ⟨d, hd, R, hpR, hqR, hbd⟩ := h
  have hd0 : d ≠ 0 := fun he => hd 0 (by simp) (by simp [he])
  have hpd := mul_ne_zero hp hd0
  have he : p.rightHalfPlaneRootCount = (p * d).rightHalfPlaneRootCount := by
    apply finsum_mem_congr rfl
    intro z hz
    rw [rootMultiplicity_mul hpd, rootMultiplicity_eq_zero (hd z (le_of_lt hz)), add_zero]
  rw [he, count_eq_on_halfDisk hpd hpR, count_eq_on_halfDisk hq hqR]
  exact (Complex.rouche_of_isBounded ((isOpen_lt continuous_const Complex.continuous_re).inter
      isOpen_ball) (Bornology.IsBounded.subset isBounded_ball inter_subset_right)
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (p * d)).mono (subset_univ _))
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q).mono (subset_univ _)) hbd).2.2

/-- If `p` has no zero on the imaginary axis and `d` has none in the closed right half-plane,
then `p` passes the boundary test against its exact multiple `p*d`. No radius or nonvanishing
assumption on a contour needs to be supplied separately.

Sources: Immediate exact-factor case of Rouché's boundary inequality; derived here. -/
theorem hasRightHalfPlaneRoucheBound_mul {p d : ℂ[X]}
    (hp : ∀ z : ℂ, z.re = 0 → p.eval z ≠ 0)
    (hd : ∀ z : ℂ, 0 ≤ z.re → d.eval z ≠ 0) : HasRightHalfPlaneRoucheBound p (p * d) := by
  let R : ℝ := (p * d).cauchyBound
  refine ⟨d, hd, R, le_rfl, le_rfl, ?_⟩
  intro z hz
  let U := {w : ℂ | 0 < w.re} ∩ ball 0 R
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  change z ∈ frontier U at hz
  rw [hU.frontier_eq] at hz
  have hcl : closure U ⊆ {w : ℂ | 0 ≤ w.re} := by
    apply closure_minimal _ (isClosed_le continuous_const Complex.continuous_re)
    intro w hw
    exact (show 0 < w.re from hw.1).le
  have hre : 0 ≤ z.re := hcl hz.1
  have hpd : p * d ≠ 0 := mul_ne_zero (fun he => hp 0 rfl (by simp [he]))
    (fun he => hd 0 (by simp) (by simp [he]))
  have hn : (p * d).eval z ≠ 0 := by
    intro he
    have hpr : p.eval z = 0 := (mul_eq_zero.mp ((eval_mul ..).symm.trans he)).resolve_right
      (hd z hre)
    apply hz.2
    exact ⟨lt_of_le_of_ne hre (fun heq => hp z heq.symm hpr), mem_ball_zero_iff.mpr
      (show ‖z‖ < R from (show (p * d).IsRoot z from he).norm_lt_cauchyBound hpd)⟩
  simpa using norm_pos_iff.mpr hn

end Polynomial
