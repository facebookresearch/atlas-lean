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
global model (each allele of individual `i` carries the blend `(1 − A_i) β^Eur + A_i β^Afr` at that
individual's global ancestry `A_i`). Their Proposition 2 gives approximate expected squared
correlations under assumptions (A)–(E). The global-model input below freezes `A_i` at the cohort
mean `ā`.

This module formalizes the exact algebra behind the leading terms:

* `bexp`: the expectation over a local-ancestry indicator `a ∈ {0, 1}` with `P(a = 1) = ā` (a
  probability expectation for `0 ≤ ā ≤ 1`).
* `localTot_moment`, `localPar_moment`, `partial_variance_moment`: the per-marker cross moments,
  given the effects and per unit common dosage variance, of each score with the genetic value under
  the local model. The partial score's moment is exactly `(1 − ā) (β^Eur)²`, because `a (1 − a) = 0`
  on `{0, 1}`.
* `globalPar_moment`: the same moment with the blend frozen at the cohort mean `ā`, a leading-term
  input. The source's global model blends with each individual's own global ancestry `A_i`; in a
  heterogeneous cohort, under the common dosage-variance simplification and if `E[a | A_i] = A_i`,
  the exact moment minus the frozen one is `−β^Eur (β^Afr − β^Eur) Var(A_i)` (in general the
  factor is `Cov(a, A_i)`).
* `cor2`: a squared correlation `cov²/(var_S · var_y)`, with totalized division.
* `tot_eq`, `parGlo_eq`, `parLoc_eq`: after replacing the sums over markers by `p` times the effect
  moments, with equal ancestry-specific effect variances `σ²_Eur = σ²_Afr = r²/(2 p v)`, `τ = ρ σ²`,
  per-allele dosage variance `v` (summing the two haplotypes' contributions uses the negligible
  cross-haplotype allele covariance of assumption (E)) and the normalization `Var y = 1`, the
  leading terms are exactly `r²(1 − ā + ρ ā)²` (the total score, under both models),
  `r²(1 − ā)(1 − ā + ρ ā)²` (partial, global) and `r²(1 − ā)` (partial, local). The variance
  reading needs `p, v > 0`.
* At `ā = 1` the partial score is constant and its ordinary correlation is undefined; the value `0`
  there is the polynomial extension of the leading terms, which Lean's totalized division matches.
* `parGlo_lt_parLoc`: for `r² > 0`, `0 < ā < 1` and `−1 < ρ < 1` the partial-score term is strictly
  smaller under the global model, while the total-score term is the same under both.

The approximation steps themselves — replacing sums over markers by their expectations, the
frequency assumptions (A) and (D), the individual-level treatment of global ancestry — and
Proposition 1 are not formalized here and are not stated as theorems.

## References

* A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, "Hidden structure in polygenic scores
  and the challenge of disentangling ancestry interactions in admixed populations", Genetics 231
  (2025), iyaf213, Results, Proposition 2, items 1–3 (with Eq. (2) for `r²` and `ρ`, and the
  model and derivation in Supplemental Material S4–S6).
-/

namespace Domains.Biology.StatisticalGenetics.AdmixedPartialPGS

/-- The expectation `(1 − ā) f(0) + ā f(1)` over a local-ancestry indicator `a ∈ {0, 1}` with
`P(a = 1) = ā`.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, "Hidden structure in polygenic
scores and the challenge of disentangling ancestry interactions in admixed populations", Genetics
231 (2025), iyaf213, Results, Proposition 2, and Supplemental Material S4–S6 (the local
ancestry indicators `a_ij ∈ {0, 1}`). -/
def bexp (abar : ℝ) (f : ℝ → ℝ) : ℝ := (1 - abar) * f 0 + abar * f 1

/-- **Local model, total score.** Given the effects, the per-marker cross moment of the total score
with the genetic value, per unit dosage variance, is `E_a[β^Eur ((1 − a) β^Eur + a β^Afr)] =
(1 − ā) (β^Eur)² + ā β^Eur β^Afr`.

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Proposition 2, and Supplemental Material S4–S6 (the local model and the total
score). -/
theorem localTot_moment (abar bE bA : ℝ) :
    bexp abar (fun a => bE * ((1 - a) * bE + a * bA)) = (1 - abar) * bE ^ 2 + abar * bE * bA := by
  unfold bexp; ring

/-- **Local model, partial score.** The per-marker cross moment of the partial score with the
genetic value is `E_a[(1 − a) β^Eur ((1 − a) β^Eur + a β^Afr)] = (1 − ā) (β^Eur)²`: an
African-ancestry allele contributes nothing to the partial score.

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Proposition 2, and Supplemental Material S4–S6 (the local model and the partial
score). -/
theorem localPar_moment (abar bE bA : ℝ) :
    bexp abar (fun a => (1 - a) * bE * ((1 - a) * bE + a * bA)) = (1 - abar) * bE ^ 2 := by
  unfold bexp; ring

/-- The partial score's own per-marker second moment is `E_a[(1 − a)²] (β^Eur)² = (1 − ā) (β^Eur)²`.

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Proposition 2, and Supplemental Material S4–S6 (the partial score). -/
theorem partial_variance_moment (abar bE : ℝ) :
    bexp abar (fun a => ((1 - a) * bE) ^ 2) = (1 - abar) * bE ^ 2 := by
  unfold bexp; ring

/-- **Frozen-ancestry partial score.** With every allele carrying the blend
`β^G = (1 − ā) β^Eur + ā β^Afr` at the cohort mean `ā`, the per-marker cross moment of the partial
score with the genetic value is `(1 − ā) β^Eur β^G`. This is a leading-term input: the source's
global model blends with each individual's own global ancestry `A_i`. Under the common
dosage-variance simplification and if `E[a | A_i] = A_i`, the exact moment minus this frozen one is
`−β^Eur (β^Afr − β^Eur) Var(A_i)`; in general the factor is `Cov(a, A_i)`.

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Proposition 2 (the global model and the partial score). -/
theorem globalPar_moment (abar bE bA : ℝ) :
    bexp abar (fun a => (1 - a) * bE * ((1 - abar) * bE + abar * bA)) =
      (1 - abar) * (bE * ((1 - abar) * bE + abar * bA)) := by
  unfold bexp; ring

/-- A squared correlation `cov²/(var_S · var_y)`, with totalized division. When the score is
constant (`var_S = 0`) the ordinary correlation is undefined and this expression is `0`.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Proposition 2 (the squared correlation of a score with the phenotype). -/
noncomputable def cor2 (cov varS varY : ℝ) : ℝ := cov ^ 2 / (varS * varY)

/-- The common effect variance `σ² = r²/(2 p v)` for `p` markers and per-allele dosage variance `v`.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Eq. (2) (the meaning of `r²`), with the effect-variance normalization
`σ²_A = r²/(2 ∑ f_j^A (1 − f_j^A))` of the model. -/
noncomputable def sigma2 (r2 p v : ℝ) : ℝ := r2 / (2 * p * v)

/-- With totalized division, `cor2 (c X) c 1 = c X²` for every `c` (both sides vanish at `c = 0`).

Derived here. -/
theorem cor2_self_mul (c X : ℝ) : cor2 (c * X) c 1 = c * X ^ 2 := by
  unfold cor2
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · field_simp

/-- **Total score, under both models.** With the effect moments `E[(β^Eur)²] = σ²` and
`E[β^Eur β^Afr] = ρ σ²`, the leading-term covariance `2 v p ((1 − ā) σ² + ā ρ σ²)` and variance
`2 v p σ²` give squared correlation `r²(1 − ā + ρ ā)²`. The same covariance input arises under the
local model (averaging `localTot_moment` over the effect moments) and, with the blend frozen at
`ā`, under the global model; so the total score does not separate the two.

Derived here, from the moment substitution.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Proposition 2, item 1
(`E_Glo[Cor²(TotPGS, y)] ≈ r²(1 − ā + ρ ā)² ≈ E_Loc[Cor²(TotPGS, y)]`). -/
theorem tot_eq {p v : ℝ} (hp : p ≠ 0) (hv : v ≠ 0) (r2 abar rho : ℝ) :
    cor2 (2 * v * p * ((1 - abar) * sigma2 r2 p v + abar * (rho * sigma2 r2 p v)))
        (2 * v * p * sigma2 r2 p v) 1 = r2 * (1 - abar + rho * abar) ^ 2 := by
  have k : 2 * v * p * sigma2 r2 p v = r2 := by unfold sigma2; field_simp
  have e : 2 * v * p * ((1 - abar) * sigma2 r2 p v + abar * (rho * sigma2 r2 p v)) =
      r2 * (1 - abar + rho * abar) := by linear_combination (1 - abar + rho * abar) * k
  rw [e, k, cor2_self_mul]

/-- **Partial score, global model (frozen ancestry).** The leading-term covariance
`2 v p (1 − ā)((1 − ā) σ² + ā ρ σ²)` (from `globalPar_moment`) and variance `2 v p (1 − ā) σ²`
(from `partial_variance_moment`) give `r²(1 − ā)(1 − ā + ρ ā)²`.

Derived here, from the moment substitution.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Proposition 2, item 2 (`E_Glo[Cor²(ParPGS, y)] ≈ r²(1 − ā)(1 − ā + ρ ā)²`). -/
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
Results, Proposition 2, item 2 (`E_Loc[Cor²(ParPGS, y)] ≈ r²(1 − ā)`). -/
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
`r²(1 − ā)`, while the total-score term is the same under both models (`tot_eq`).

Derived here.

Source: A. J. Aw, R. Mandla, Z. Shi, B. Pasaniuc and I. Mathieson, Genetics 231 (2025), iyaf213,
Results, Proposition 2, item 3 (the partial score separates the two models; the total score does
not). -/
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
