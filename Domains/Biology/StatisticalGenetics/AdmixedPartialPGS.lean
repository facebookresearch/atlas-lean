/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Partial and total polygenic scores under local and global ancestry models

Aw, Mandla, Shi, Pasaniuc and Mathieson compare a total polygenic score (European effects on every
allele) and a partial score (European effects on European-ancestry alleles only) in a two-way
admixed cohort, under a local model (each allele carries the effect of its local ancestry) and a
global model (each allele carries the blend `(1 − ā) β^Eur + ā β^Afr`). Their Proposition 2 gives
approximate expected squared correlations under assumptions (A)–(E).

This module formalizes the exact algebra behind the leading terms:

* `bexp`: the expectation over a local-ancestry indicator `a ∈ {0, 1}` with `P(a = 1) = ā`.
* `localTot_moment`, `localPar_moment`, `globalPar_moment`: the per-marker cross moments, given the
  effects, of each score with the genetic value. Under the local model the partial score's moment is
  exactly `(1 − ā) (β^Eur)²`, because `a (1 − a) = 0` on `{0, 1}`.
* `cor2`: a squared correlation `cov²/(var_S · var_y)`, with totalized division.
* `totGlo_eq`, `totLoc_eq`, `parGlo_eq`, `parLoc_eq`: after replacing the sums over markers by `p`
  times the effect moments, with equal ancestry-specific effect variances
  `σ²_Eur = σ²_Afr = r²/(2 p v)`, `τ = ρ σ²`, per-allele dosage variance `v` and `Var y = 1`, the
  four leading terms are exactly `r²(1 − ā + ρ ā)²` (both total scores), `r²(1 − ā)(1 − ā + ρ ā)²`
  (partial, global) and `r²(1 − ā)` (partial, local). At `ā = 1` the partial score vanishes and
  the totalized expressions give `0`, matching the formulas.
* `parGlo_lt_parLoc`: for `r² > 0`, `0 < ā < 1` and `−1 < ρ < 1` the partial-score term is strictly
  smaller under the global model, while the two total-score terms coincide.

The approximation steps themselves — replacing sums over markers by their expectations, the
frequency assumptions (A) and (D), and the treatment of global ancestry — and Proposition 1 are
not formalized here and are not stated as theorems.

## References

* A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, "Hidden structure in polygenic scores
  and the challenge of disentangling ancestry interactions in admixed populations", Genetics 231
  (2025), iyaf213, Equations (1)–(7) and Proposition 2.
-/

namespace Domains.Biology.StatisticalGenetics.AdmixedPartialPGS

/-- The expectation `(1 − ā) f(0) + ā f(1)` over a local-ancestry indicator `a ∈ {0, 1}` with
`P(a = 1) = ā`.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, "Hidden structure in polygenic
scores and the challenge of disentangling ancestry interactions in admixed populations", Genetics
231 (2025), iyaf213, Equations (1)–(3) (the local ancestry indicators `a_ij ∈ {0, 1}`). -/
def bexp (abar : ℝ) (f : ℝ → ℝ) : ℝ := (1 - abar) * f 0 + abar * f 1

/-- **Local model, total score.** Given the effects, the per-marker cross moment of the total score
with the genetic value, per unit dosage variance, is `E_a[β^Eur ((1 − a) β^Eur + a β^Afr)] =
(1 − ā) (β^Eur)² + ā β^Eur β^Afr`.

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Equations (4)–(7) (the local model and the total score). -/
theorem localTot_moment (abar bE bA : ℝ) :
    bexp abar (fun a => bE * ((1 - a) * bE + a * bA)) = (1 - abar) * bE ^ 2 + abar * bE * bA := by
  unfold bexp; ring

/-- **Local model, partial score.** The per-marker cross moment of the partial score with the
genetic value is `E_a[(1 − a) β^Eur ((1 − a) β^Eur + a β^Afr)] = (1 − ā) (β^Eur)²`: an
African-ancestry allele contributes nothing to the partial score.

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Equations (4)–(7) (the local model and the partial score). -/
theorem localPar_moment (abar bE bA : ℝ) :
    bexp abar (fun a => (1 - a) * bE * ((1 - a) * bE + a * bA)) = (1 - abar) * bE ^ 2 := by
  unfold bexp; ring

/-- The partial score's own per-marker second moment is `E_a[(1 − a)²] (β^Eur)² = (1 − ā) (β^Eur)²`.

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Equations (4)–(7) (the partial score). -/
theorem partial_variance_moment (abar bE : ℝ) :
    bexp abar (fun a => ((1 - a) * bE) ^ 2) = (1 - abar) * bE ^ 2 := by
  unfold bexp; ring

/-- **Global model, partial score.** With every allele carrying the blended effect
`β^G = (1 − ā) β^Eur + ā β^Afr`, the per-marker cross moment of the partial score with the genetic
value is `(1 − ā) β^Eur β^G`.

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Equations (4)–(7) (the global model). -/
theorem globalPar_moment (abar bE bA : ℝ) :
    bexp abar (fun a => (1 - a) * bE * ((1 - abar) * bE + abar * bA)) =
      (1 - abar) * (bE * ((1 - abar) * bE + abar * bA)) := by
  unfold bexp; ring

/-- A squared correlation `cov²/(var_S · var_y)`, with totalized division.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Proposition 2 (the squared correlation of a score with the phenotype). -/
noncomputable def cor2 (cov varS varY : ℝ) : ℝ := cov ^ 2 / (varS * varY)

/-- The leading-term inputs: `p` markers, per-allele dosage variance `v` (so `2v` per marker), and
the common effect variance `σ² = r²/(2 p v)`.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Equation (6) (`σ²_A = r²/(2 ∑ f_j^A (1 − f_j^A))`). -/
noncomputable def sigma2 (r2 p v : ℝ) : ℝ := r2 / (2 * p * v)

/-- With totalized division, `cor2 (c X) c 1 = c X²` for every `c` (both sides vanish at `c = 0`).

Derived here. -/
theorem cor2_self_mul (c X : ℝ) : cor2 (c * X) c 1 = c * X ^ 2 := by
  unfold cor2
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · field_simp

/-- **Total score, global model.** With the effect moments `E[(β^Eur)²] = σ²` and
`E[β^Eur β^Afr] = ρ σ²`, the leading-term covariance `2 v p ((1 − ā) σ² + ā ρ σ²)` and variance
`2 v p σ²` give squared correlation `r²(1 − ā + ρ ā)²`.

Derived here, from the moment substitution.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Proposition 2 (`E_Glo[Cor²(TotPGS, y)] ≈ r²(1 − ā + ρ ā)²`). -/
theorem totGlo_eq {p v : ℝ} (hp : p ≠ 0) (hv : v ≠ 0) (r2 abar rho : ℝ) :
    cor2 (2 * v * p * ((1 - abar) * sigma2 r2 p v + abar * (rho * sigma2 r2 p v)))
        (2 * v * p * sigma2 r2 p v) 1 = r2 * (1 - abar + rho * abar) ^ 2 := by
  have k : 2 * v * p * sigma2 r2 p v = r2 := by unfold sigma2; field_simp
  have e : 2 * v * p * ((1 - abar) * sigma2 r2 p v + abar * (rho * sigma2 r2 p v)) =
      r2 * (1 - abar + rho * abar) := by linear_combination (1 - abar + rho * abar) * k
  rw [e, k, cor2_self_mul]

/-- **Total score, local model.** Averaging `localTot_moment` over the effects gives the same
cross moment `(1 − ā) σ² + ā ρ σ²` as the global model, hence the same leading term
`r²(1 − ā + ρ ā)²`.

Derived here, from the moment substitution.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Proposition 2 (`E_Loc[Cor²(TotPGS, y)] ≈ r²(1 − ā + ρ ā)²`). -/
theorem totLoc_eq {p v : ℝ} (hp : p ≠ 0) (hv : v ≠ 0) (r2 abar rho : ℝ) :
    cor2 (2 * v * p * ((1 - abar) * sigma2 r2 p v + abar * (rho * sigma2 r2 p v)))
        (2 * v * p * sigma2 r2 p v) 1 = r2 * (1 - abar + rho * abar) ^ 2 :=
  totGlo_eq hp hv r2 abar rho

/-- **Partial score, global model.** The leading-term covariance
`2 v p (1 − ā)((1 − ā) σ² + ā ρ σ²)` (from `globalPar_moment`) and variance `2 v p (1 − ā) σ²`
(from `partial_variance_moment`) give `r²(1 − ā)(1 − ā + ρ ā)²`.

Derived here, from the moment substitution.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Proposition 2 (`E_Glo[Cor²(ParPGS, y)] ≈ r²(1 − ā)(1 − ā + ρ ā)²`). -/
theorem parGlo_eq {p v : ℝ} (hp : p ≠ 0) (hv : v ≠ 0) (r2 abar rho : ℝ) :
    cor2 (2 * v * p * ((1 - abar) * ((1 - abar) * sigma2 r2 p v + abar * (rho * sigma2 r2 p v))))
        (2 * v * p * ((1 - abar) * sigma2 r2 p v)) 1 =
      r2 * (1 - abar) * (1 - abar + rho * abar) ^ 2 := by
  have k : 2 * v * p * sigma2 r2 p v = r2 := by unfold sigma2; field_simp
  have e1 : 2 * v * p * ((1 - abar) * ((1 - abar) * sigma2 r2 p v +
      abar * (rho * sigma2 r2 p v))) = (r2 * (1 - abar)) * (1 - abar + rho * abar) := by
    linear_combination (1 - abar) * (1 - abar + rho * abar) * k
  have e2 : 2 * v * p * ((1 - abar) * sigma2 r2 p v) = r2 * (1 - abar) := by
    linear_combination (1 - abar) * k
  rw [e1, e2, cor2_self_mul]

/-- **Partial score, local model.** The leading-term covariance and variance are both
`2 v p (1 − ā) σ²` (from `localPar_moment` and `partial_variance_moment`), giving `r²(1 − ā)`.

Derived here, from the moment substitution.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Proposition 2 (`E_Loc[Cor²(ParPGS, y)] ≈ r²(1 − ā)`). -/
theorem parLoc_eq {p v : ℝ} (hp : p ≠ 0) (hv : v ≠ 0) (r2 abar : ℝ) :
    cor2 (2 * v * p * ((1 - abar) * sigma2 r2 p v)) (2 * v * p * ((1 - abar) * sigma2 r2 p v)) 1 =
      r2 * (1 - abar) := by
  have k : 2 * v * p * sigma2 r2 p v = r2 := by unfold sigma2; field_simp
  have e : 2 * v * p * ((1 - abar) * sigma2 r2 p v) = r2 * (1 - abar) := by
    linear_combination (1 - abar) * k
  rw [e]
  have h := cor2_self_mul (r2 * (1 - abar)) 1
  rw [mul_one, one_pow, mul_one] at h
  exact h

/-- **The partial score separates the models.** For `r² > 0`, `0 < ā < 1` and `−1 < ρ < 1`, the
global-model leading term `r²(1 − ā)(1 − ā + ρ ā)²` is strictly smaller than the local-model term
`r²(1 − ā)`, while the total-score terms coincide (`totLoc_eq`, `totGlo_eq`).

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Proposition 2 (the partial score separates the two models; the total score does not). -/
theorem parGlo_lt_parLoc {r2 abar rho : ℝ} (hr : 0 < r2) (ha0 : 0 < abar) (ha1 : abar < 1)
    (hρ0 : -1 < rho) (hρ1 : rho < 1) :
    r2 * (1 - abar) * (1 - abar + rho * abar) ^ 2 < r2 * (1 - abar) := by
  have hX1 : 1 - abar + rho * abar < 1 := by nlinarith
  have hX2 : -1 < 1 - abar + rho * abar := by nlinarith
  have hsq : (1 - abar + rho * abar) ^ 2 < 1 := by nlinarith
  have hc : 0 < r2 * (1 - abar) := mul_pos hr (by linarith)
  calc r2 * (1 - abar) * (1 - abar + rho * abar) ^ 2 < r2 * (1 - abar) * 1 :=
        mul_lt_mul_of_pos_left hsq hc
    _ = r2 * (1 - abar) := mul_one _

end Domains.Biology.StatisticalGenetics.AdmixedPartialPGS
