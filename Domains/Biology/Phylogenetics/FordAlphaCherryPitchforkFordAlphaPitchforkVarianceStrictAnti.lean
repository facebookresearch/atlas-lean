/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaModel
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Limiting pitchfork variance under Ford's alpha model

This module proves that the limiting pitchfork variance `fordTauSq` decreases
strictly on `[0, 1]` from `23 / 420` to `0` (`ford_alpha_pitchfork_variance_strictAnti`).
The proof writes `fordTauSq` as a quotient `N / D` of polynomials, shows `D > 0`
on `[0, 1]`, and shows the derivative is negative on `(0, 1)` because its numerator
is the negation of a Bernstein sum with positive coefficients.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (iii).
-/

@[expose] public section

namespace Domains.Biology.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti

open Domains.Biology.Phylogenetics.FordAlphaModel
open Polynomial Set

private noncomputable def Npoly : Polynomial ℝ :=
  69 - 204 * X + 231 * X ^ 2 - 120 * X ^ 3 + 24 * X ^ 4
private noncomputable def Dpoly : Polynomial ℝ :=
  1260 - 3408 * X + 3440 * X ^ 2 - 1536 * X ^ 3 + 256 * X ^ 4
private noncomputable def Bfun (x : ℝ) : ℝ :=
  21888 * (1 - x) ^ 6 + 23928 * x * (1 - x) ^ 5 + 12456 * x ^ 2 * (1 - x) ^ 4 +
  6768 * x ^ 3 * (1 - x) ^ 3 + 3216 * x ^ 4 * (1 - x) ^ 2 + 792 * x ^ 5 * (1 - x) +
  72 * x ^ 6
private lemma eval_Npoly_eq (x : ℝ) :
    eval x Npoly = (1 - x) * (-24 * x ^ 3 + 96 * x ^ 2 - 135 * x + 69) := by
  simp [Npoly]
  ring
private lemma eval_Dpoly_factored (x : ℝ) :
    eval x Dpoly = ((3 - 2 * x) ^ 2 * (5 - 4 * x)) * (4 * (7 - 4 * x)) := by
  simp [Dpoly]
  ring
private lemma ford_eq (x : ℝ) : fordTauSq x = eval x Npoly / eval x Dpoly := by
  have hN := eval_Npoly_eq x
  have hD := eval_Dpoly_factored x
  simp [fordTauSq, hN, hD, div_mul_div_comm]
private lemma Dpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < eval x Dpoly := by
  have hD := eval_Dpoly_factored x
  rw [hD]
  have hx1 : 0 ≤ x := hx.1
  have hx2 : x ≤ 1 := hx.2
  have h1 : 0 < 3 - 2 * x := by linarith
  have h2 : 0 < 5 - 4 * x := by linarith
  have h3 : 0 < 7 - 4 * x := by linarith
  positivity
private lemma Bpos (x : ℝ) (hx1 : 0 < x) (hx2 : x < 1) : 0 < Bfun x := by
  have h1x : 0 < 1 - x := by linarith
  simp only [Bfun]
  positivity
private lemma deriv_num_eq (x : ℝ) :
    eval x (derivative Npoly) * eval x Dpoly - eval x Npoly * eval x (derivative Dpoly) =
    -Bfun x := by
  simp [Npoly, Dpoly, Bfun]
  ring
private lemma fun_eq : fordTauSq = fun x => eval x Npoly / eval x Dpoly := by
  funext x
  exact ford_eq x
private lemma cont_on : ContinuousOn fordTauSq (Icc (0 : ℝ) 1) := by
  have hN : ContinuousOn (fun x => eval x Npoly) (Icc (0 : ℝ) 1) :=
    Npoly.continuous.continuousOn
  have hD : ContinuousOn (fun x => eval x Dpoly) (Icc (0 : ℝ) 1) :=
    Dpoly.continuous.continuousOn
  have hdiv : ContinuousOn (fun x => eval x Npoly / eval x Dpoly) (Icc (0 : ℝ) 1) :=
    hN.div hD (fun x hx => ne_of_gt (Dpos x hx))
  simpa [fun_eq] using hdiv
private lemma tau_deriv_neg (x : ℝ) (hx : x ∈ interior (Icc (0 : ℝ) 1)) :
    deriv fordTauSq x < 0 := by
  rw [interior_Icc] at hx
  have hx1 : 0 < x := hx.1
  have hx2 : x < 1 := hx.2
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hx1, le_of_lt hx2⟩
  have hDne : eval x Dpoly ≠ 0 := ne_of_gt (Dpos x hxIcc)
  have hN : HasDerivAt (fun x => eval x Npoly) (eval x (derivative Npoly)) x :=
    Npoly.hasDerivAt x
  have hD : HasDerivAt (fun x => eval x Dpoly) (eval x (derivative Dpoly)) x :=
    Dpoly.hasDerivAt x
  have hdiv : HasDerivAt (fun x => eval x Npoly / eval x Dpoly)
      ((eval x (derivative Npoly) * eval x Dpoly - eval x Npoly * eval x (derivative Dpoly)) /
      (eval x Dpoly) ^ 2) x :=
    hN.div hD hDne
  have hfun : HasDerivAt fordTauSq
      ((eval x (derivative Npoly) * eval x Dpoly - eval x Npoly * eval x (derivative Dpoly)) /
      (eval x Dpoly) ^ 2) x := by
    simpa [fun_eq] using hdiv
  have hderiv : deriv fordTauSq x =
      ((eval x (derivative Npoly) * eval x Dpoly - eval x Npoly * eval x (derivative Dpoly)) /
      (eval x Dpoly) ^ 2) :=
    hfun.deriv
  rw [hderiv, deriv_num_eq x]
  have hB : 0 < Bfun x := Bpos x hx1 hx2
  have hD2 : 0 < (eval x Dpoly) ^ 2 := sq_pos_of_ne_zero hDne
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hB) hD2

/-- **Limiting pitchfork variance under Ford's alpha model.** The limiting variance
`τ²` of `Aₙ / √n` decreases strictly on `[0, 1]` from `23 / 420` to `0`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (iii). -/
public theorem ford_alpha_pitchfork_variance_strictAnti :
    (StrictAntiOn fordTauSq (Set.Icc (0 : ℝ) 1) ∧ fordTauSq 0 = 23 / 420 ∧
      fordTauSq 1 = 0)
    := by
  refine ⟨?_, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) cont_on
    exact tau_deriv_neg
  · simp [fordTauSq]
    norm_num
  · simp [fordTauSq]

end Domains.Biology.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti
