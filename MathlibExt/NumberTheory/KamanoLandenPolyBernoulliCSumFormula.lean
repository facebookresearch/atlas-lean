/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.ModifyLast
public import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliGeneralizedMultiplePolylogSumFormula
import Mathlib.Tactic.Ring

/-!
# Sum formulas for generalized poly-Bernoulli numbers

For any Landen data, real weight vectors $\beta, \gamma$, real $\mu$, and integers $k \ge 1$ and
$n \ge 0$, the weighted composition sum of $C_n$ is $B_n$ at the singleton index $(k)$ with
weights $(\beta + \mu\gamma, \beta)$. It is also $C_n$ at the index of $k$ ones with weights
$(\beta, \beta + \mu\gamma)$. The weighted sum of $B_n$ gives the same two expressions with
$\gamma$ in place of the unshifted weight $\beta$.

We apply the same weighted integral, substitution, and coefficient extraction to each term of
`generalizedMultiplePolylog_sum_formula`. For the second equality, increasing the singleton entry
and appending another $1$ on the all-ones side use the same recursion with the weights exchanged.
The formal-series convention includes empty weight vectors and singular matrices, unlike the
paper's $s \ge 1$ and invertibility assumptions.

## References

* Ken Kamano, *A Generalization of the Landen Connection Formula and Generalized Poly-Bernoulli
  Numbers*, INTEGERS 24 (2024), Article A77, pp. 1–12, Proposition 2, Identities (16)–(17), p. 10.
  The proof uses Proposition 1, Identity (7), and the singleton case of the dual-index relation
  in Section 2. https://doi.org/10.5281/zenodo.13768787
* Michael E. Hoffman, *Quasi-symmetric functions and mod $p$ multiple harmonic sums*, Kyushu
  Journal of Mathematics 69 (2015), pp. 345–366, Section 4, for the dual index used by Kamano.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Generalized poly-Bernoulli numbers of the second kind.** Let $g = (g_0, g_1, \dots, g_s)$ be
Landen data, where $(c_0, d_0)$ is the bottom row of the matrix $g_0$, let
$\beta, \gamma \in \mathbb{R}^s$, and let $k = (k_1, \dots, k_r)$ be a list of natural numbers;
write $k\rightarrow = (k_1, \dots, k_r, 1)$, with $k\rightarrow = (1)$ when $k$ is empty. Let
$z(t) \in \mathbb{R}[[t]]$ be the power series of $(e^t - 1)/(c_0 e^t + d_0)$ (the zero series
when $c_0 + d_0 = 0$). The numbers $B_n^{(k, g, (\beta, \gamma))} \in \mathbb{R}$, $n \ge 0$, are
defined by
$$\frac{d}{dt} \mathrm{Li}_{k\rightarrow}(g; (\beta, \gamma); z(t)) =
\sum_{n \ge 0} B_n^{(k, g, (\beta, \gamma))} \frac{t^n}{n!},$$
where $\mathrm{Li}_{k\rightarrow}(g; (\beta, \gamma); z)$ is Kamano's generalized multiple
polylogarithm, into which the series $z(t)$ is substituted.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 4. -/
public noncomputable def generalizedPolyBernoulliB (D : LandenData) (β γ : Fin D.s → ℝ)
    (k : List ℕ) (n : ℕ) : ℝ :=
  n.factorial * coeff n (derivative (subst (landenExpVariable D)
    (generalizedMultiplePolylog D β γ (k ++ [1]))))

private noncomputable def weightedIntegral (w : ℝ⟦X⟧) : ℝ⟦X⟧ →ₗ[ℝ] ℝ⟦X⟧ where
  toFun f := integralDivX (w * f)
  map_add' f g := by
    ext m
    simp [integralDivX, mul_add, add_div]
  map_smul' r f := by
    ext m
    simp [integralDivX, smul_eq_mul, mul_div_assoc]

/-- **Coefficient expression for $B_n$ at a nonempty index.** For Landen data $D$, real weights
$\beta,\gamma$, a nonempty index $k$ and $n\ge 0$, $B_n$ is $(n+1)!$ times the coefficient of
$t^{n+1}$ after integrating the polylogarithm at $k$ against the weighted form for $\gamma$
and substituting the Landen exponential variable. -/
public theorem generalizedPolyBernoulliB_eq_coeff (D : LandenData) (β γ : Fin D.s → ℝ)
    (k : List ℕ) (hk : k ≠ []) (n : ℕ) :
    generalizedPolyBernoulliB D β γ k n = (n + 1).factorial * coeff (n + 1)
      (subst (landenExpVariable D)
        (integralDivX (D.formSeries γ * generalizedMultiplePolylog D β γ k))) := by
  rw [generalizedPolyBernoulliB, generalizedMultiplePolylog_right D β γ k hk,
    coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private noncomputable def bernoulliCoeffMap (D : LandenData) (w : Fin D.s → ℝ) (n : ℕ) :
    ℝ⟦X⟧ →ₗ[ℝ] ℝ :=
  let hz : HasSubst (landenExpVariable D) :=
    .of_constantCoeff_zero' (constantCoeff_landenExpVariable D)
  ((n + 1).factorial : ℝ) •
    (coeff (n + 1) ∘ₗ (substAlgHom hz).toLinearMap ∘ₗ weightedIntegral (D.formSeries w))

private theorem bernoulliCoeffMap_apply (D : LandenData) (w : Fin D.s → ℝ) (n : ℕ)
    (f : ℝ⟦X⟧) :
    bernoulliCoeffMap D w n f = (n + 1).factorial * coeff (n + 1)
      (subst (landenExpVariable D) (integralDivX (D.formSeries w * f))) := by
  simp only [bernoulliCoeffMap, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, coe_substAlgHom, smul_eq_mul]
  rfl

private theorem C_eq_extract (D : LandenData) (β δ : Fin D.s → ℝ) (n : ℕ)
    {l : List ℕ} (hne : l ≠ []) (hpos : ∀ a ∈ l, 0 < a) :
    generalizedPolyBernoulliC D β δ l n =
      bernoulliCoeffMap D β n (generalizedMultiplePolylog D β δ l) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((hpos _ (List.getLast_mem hne)).ne')
  have hl := List.dropLast_concat_getLast hne
  rw [hm] at hl
  rw [bernoulliCoeffMap_apply, generalizedPolyBernoulliC_eq_coeff, ← hl, List.modifyLast_concat,
    generalizedMultiplePolylog_up]

private theorem singleton_polylog_eq_replicate (D : LandenData) (α β : Fin D.s → ℝ) (j : ℕ) :
    generalizedMultiplePolylog D α β [j + 1] =
      generalizedMultiplePolylog D β α (List.replicate (j + 1) 1) := by
  induction j with
  | zero => simp [generalizedMultiplePolylog_one]
  | succ j ih =>
    rw [List.replicate_succ', generalizedMultiplePolylog_right D β α _ (by simp)]
    simpa using (generalizedMultiplePolylog_up D α β [] j).trans
      (congrArg (fun f => integralDivX (D.formSeries α * f)) ih)

/-- **Sum formula for generalized poly-Bernoulli numbers $C_n$.** Let $g = (g_0, g_1, \dots, g_s)$
be Landen data, let $\beta, \gamma \in \mathbb{R}^s$, let $\mu$ be a real number, and let $k \ge 1$
and $n \ge 0$ be integers. Write $B_n$ and $C_n$ for Kamano's generalized poly-Bernoulli numbers of
the second and first kind, $d(\mathbf{k})$ for the number of entries of an index $\mathbf{k}$, and
$\{1\}^k = (1, \dots, 1)$ for the index of $k$ ones. Then
$$\sum_{|\mathbf{k}| = k} \mu^{d(\mathbf{k}) - 1} C_n^{(\mathbf{k}, g, (\beta, \gamma))} =
B_n^{((k), g, (\beta + \mu\gamma, \beta))} =
C_n^{(\{1\}^k, g, (\beta, \beta + \mu\gamma))},$$
where the sum runs over all compositions $\mathbf{k}$ of $k$, that is, all tuples of positive
integers with sum $k$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Proposition 2,
Identity (16). -/
public theorem generalizedPolyBernoulliC_sum_formula (D : LandenData)
    (β γ : Fin D.s → ℝ) (μ : ℝ) (k n : ℕ) (hk : 0 < k) :
    ∑ c : Composition k, μ ^ (c.length - 1) * generalizedPolyBernoulliC D β γ c.blocks n =
        generalizedPolyBernoulliB D (β + μ • γ) β [k] n ∧
      generalizedPolyBernoulliB D (β + μ • γ) β [k] n =
        generalizedPolyBernoulliC D β (β + μ • γ) (List.replicate k 1) n := by
  have hB : generalizedPolyBernoulliB D (β + μ • γ) β [k] n =
      bernoulliCoeffMap D β n (generalizedMultiplePolylog D (β + μ • γ) β [k]) := by
    rw [generalizedPolyBernoulliB_eq_coeff _ _ _ _ (by simp), bernoulliCoeffMap_apply]
  constructor
  · rw [hB, ← generalizedMultiplePolylog_sum_formula D β γ β μ k hk, map_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [map_smul, smul_eq_mul,
        C_eq_extract D β γ n (mt c.blocks_eq_nil.mp hk.ne') (fun a ha => c.one_le_blocks ha)]
  · rw [hB, C_eq_extract D β _ n (by simp [List.replicate_eq_nil_iff, hk.ne']) (by simp)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [singleton_polylog_eq_replicate]

/-- **Sum formula for generalized poly-Bernoulli numbers $B_n$.** Let $g = (g_0, g_1, \dots, g_s)$
be Landen data, let $\beta, \gamma \in \mathbb{R}^s$, let $\mu$ be a real number, and let $k \ge 1$
and $n \ge 0$ be integers. Write $B_n$ and $C_n$ for Kamano's generalized poly-Bernoulli numbers of
the second and first kind, $d(\mathbf{k})$ for the number of entries of an index $\mathbf{k}$, and
$\{1\}^k = (1, \dots, 1)$ for the index of $k$ ones. Then
$$\sum_{|\mathbf{k}| = k} \mu^{d(\mathbf{k}) - 1} B_n^{(\mathbf{k}, g, (\beta, \gamma))} =
B_n^{((k), g, (\beta + \mu\gamma, \gamma))} =
C_n^{(\{1\}^k, g, (\gamma, \beta + \mu\gamma))},$$
where the sum runs over all compositions $\mathbf{k}$ of $k$, that is, all tuples of positive
integers with sum $k$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Proposition 2,
Identity (17). -/
public theorem generalizedPolyBernoulliB_sum_formula (D : LandenData)
    (β γ : Fin D.s → ℝ) (μ : ℝ) (k n : ℕ) (hk : 0 < k) :
    ∑ c : Composition k, μ ^ (c.length - 1) * generalizedPolyBernoulliB D β γ c.blocks n =
        generalizedPolyBernoulliB D (β + μ • γ) γ [k] n ∧
      generalizedPolyBernoulliB D (β + μ • γ) γ [k] n =
        generalizedPolyBernoulliC D γ (β + μ • γ) (List.replicate k 1) n := by
  have hB (δ : Fin D.s → ℝ) {l : List ℕ} (hne : l ≠ []) :
      generalizedPolyBernoulliB D δ γ l n =
        bernoulliCoeffMap D γ n (generalizedMultiplePolylog D δ γ l) := by
    rw [generalizedPolyBernoulliB_eq_coeff _ _ _ _ hne, bernoulliCoeffMap_apply]
  constructor
  · rw [hB _ (by simp), ← generalizedMultiplePolylog_sum_formula D β γ γ μ k hk, map_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [map_smul, smul_eq_mul, hB β (mt c.blocks_eq_nil.mp hk.ne')]
  · rw [hB _ (by simp),
      C_eq_extract D γ _ n (by simp [List.replicate_eq_nil_iff, hk.ne']) (by simp)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [singleton_polylog_eq_replicate]

end

end MetaMathlibExt
