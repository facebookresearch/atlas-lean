/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BetaMoments
public import MathlibExt.Probability.Distributions.BinomialMoments
import MathlibExt.Probability.Distributions.BetaMeasurable
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped unitInterval

private lemma continuous_beta_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (betaMeasure a b) := by
  let _ := isProbabilityMeasureBeta ha hb
  have h := hf.continuousOn.integrableOn_compact (μ := betaMeasure a b)
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  change Integrable f ((betaMeasure a b).restrict (Set.Icc 0 1)) at h
  have mem : ∀ᵐ x ∂betaMeasure a b, x ∈ Set.Icc (0:ℝ) 1 :=
    (ae_mem_Ioo_betaMeasure a b).mono fun _ hx => ⟨hx.1.le, hx.2.le⟩
  rwa [Measure.restrict_eq_self_of_ae_mem mem] at h

/-- **The minimax estimate of a Bernoulli probability shrinks the count toward half its range.**
Observe the success count $k$ in $n>0$ independent Bernoulli trials. Under squared loss,
$(k+\sqrt n/2)/(n+\sqrt n)$ has risk $1/[4(1+\sqrt n)^2]$ at every success probability,
including zero and one. Every real deterministic function of the observed count has at least
this risk somewhere on $[0,1]$, and its integrated risk against the symmetric beta prior
with both shapes $\sqrt n/2$ is at least $1/[4(1+\sqrt n)^2]$, so this rule is Bayes for that
prior among real functions of the count.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.7, p. 663: part (e) for the constant-risk rule (VI.13)
and its risk, and part (f) for its Bayes optimality under the Beta$(\sqrt n/2,\sqrt n/2)$ prior
and the resulting exact minimax risk $1/[4(1+\sqrt n)^2]$. The statement is restricted to
deterministic estimators that are functions of the success count (the sufficient statistic of
the hint); the source's minimax risk ranges over all estimators of the sample.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem beta_equalizer_minimax (n : ℕ) (hn : 0 < n) :
    let a := √(n:ℝ) / 2
    let m := fun k : ℕ => (k + a) / (n + 2 * a)
    let risk := fun (T : ℕ → ℝ) (p : ℝ) => ∑ k ∈ Finset.Iic n,
      (n.choose k:ℝ) * p^k * (1 - p)^(n - k) * (T k - p)^2
    let v := 1 / (4 * (1 + √(n:ℝ))^2)
    (∀ p ∈ Set.Icc (0:ℝ) 1, risk m p = v) ∧
      ∀ T, (∫ p, risk T p ∂betaMeasure a a) ≥ v ∧ ∃ p ∈ Set.Icc (0:ℝ) 1, v ≤ risk T p := by
  intro a m risk v
  have nr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have sq := sq_sqrt nr.le
  have ap : 0 < a := by dsimp [a]; positivity
  have den : 0 < (n:ℝ) + 2 * a := by positivity
  let _ := isProbabilityMeasureBeta ap ap
  let mu := betaMeasure a a
  let w := fun (k : ℕ) (p : ℝ) => p^k * (1 - p)^(n - k)
  have int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f mu := continuous_beta_integrable ap ap hf
  have cont T : Continuous (risk T) := by dsimp [risk]; fun_prop
  have equalizer (p : I) : risk m p = v := by
    let f := fun x : ℝ => ((x + a) / (n + 2 * a)-(p:ℝ))^2
    have eq : risk m p = ∫ x, f x ∂Bin(ℝ, n, p) := by
      rw [integral_map_cast_binomial]; rfl
    let c := a - (p:ℝ) * (n + 2 * a)
    have row x : f x = (x^2 + (2 * c) * x + c^2) / (n + 2 * a)^2 := by
      dsimp [f, c]; field_simp; ring
    have mean : ∫ x : ℝ, x ∂Bin(ℝ, n, p) = (p:ℝ) * n := integral_of_hasLaw_binomial HasLaw.id
    rw [eq]; simp_rw [row]; rw [integral_div, integral_add (integrable_map_cast_binomial _)
      (integrable_const _), integral_add (integrable_map_cast_binomial _)
        (integrable_map_cast_binomial _),
      integral_const_mul, integral_const, integral_sq_map_cast_binomial, mean]
    simp only [probReal_univ, one_smul]; dsimp [c, v, a]
    have sp := sqrt_pos.mpr nr
    generalize √(n:ℝ) = s at * ; rw [← sq]; have u : 0 < s^2 + 2 * (s / 2) := by positivity
    field_simp [u.ne', sp.ne']; ring
  have mass (k : ℕ) : ∫ p, w k p ∂mu = beta (a + k) (a + (n - k:ℕ)) / beta a a :=
    integral_pow_mul_one_sub_pow_betaMeasure ap ap _ _
  have center k (hk : k ≤ n) : ∫ p, w k p * p ∂mu = m k * (∫ p, w k p ∂mu) := by
    have f p : w k p * p = p^(k + 1) * (1 - p)^(n - k) := by dsimp [w]; rw [pow_succ]; ring
    simp_rw [f]; rw [integral_pow_mul_one_sub_pow_betaMeasure ap ap, mass]
    push_cast
    rw [show a + ((k:ℝ) + 1) = a + k + 1 by ring, beta_add_one_left (by positivity) (by positivity)]
    dsimp [m]; rw [Nat.cast_sub hk, show a + k + (a + ((n:ℝ)-k)) = n + 2 * a by ring]; ring
  have bayes (T : ℕ → ℝ) : (∫ p, risk m p ∂mu) ≤ ∫ p, risk T p ∂mu := by
    dsimp only [risk]; rw [integral_finsetSum _ (fun k _ => int (by fun_prop)),
      integral_finsetSum _ (fun k _ => int (by fun_prop))]; apply sum_le_sum; intro k hk
    have loss (u : ℝ) : (∫ p, (n.choose k:ℝ) * p^k * (1 - p)^(n - k) * (u - p)^2 ∂mu) =
        n.choose k * (u^2 * (∫ p, w k p ∂mu)-2 * u * (∫ p, w k p * p ∂mu) +
          (∫ p, w k p * p^2 ∂mu)) := by
      have row (p : ℝ) : (n.choose k:ℝ) * p^k * (1 - p)^(n - k) * (u - p)^2 =
          n.choose k * (u^2 * w k p - 2 * u * (w k p * p) + w k p * p^2) := by dsimp [w]; ring
      simp_rw [row]; rw [integral_const_mul, integral_add (int (by dsimp [w]; fun_prop))
        (int (by dsimp [w]; fun_prop)), integral_sub (int (by dsimp [w]; fun_prop))
        (int (by dsimp [w]; fun_prop)), integral_const_mul, integral_const_mul]
    rw [loss, loss, center k (Finset.mem_Iic.mp hk)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have pos : 0 ≤ ∫ p, w k p ∂mu := by
      rw [mass]; exact div_nonneg (beta_pos (by positivity) (by positivity)).le (beta_pos ap ap).le
    nlinarith [mul_nonneg (sq_nonneg (T k - m k)) pos]
  have em : (∫ p, risk m p ∂mu) = v := by
    calc _ = ∫ _, v ∂mu := integral_congr_ae ((ae_mem_Ioo_betaMeasure a a).mono
           fun x hx => equalizer ⟨x, ⟨hx.1.le, hx.2.le⟩⟩)
         _ = _ := by simp [mu]
  refine ⟨fun x hx => equalizer ⟨x, hx⟩, ?_⟩
  intro T; have lb := em ▸ bayes T
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one: (0:ℝ) ≤ 1)) (cont T).continuousOn
  refine ⟨lb, p, hp, lb.trans ?_⟩
  calc _ ≤ ∫ _, risk T p ∂mu := integral_mono_ae (int (cont T)) (integrable_const _)
         ((ae_mem_Ioo_betaMeasure a a).mono fun x hx => hmax ⟨hx.1.le, hx.2.le⟩)
       _ = _ := by simp [mu]

end InformationTheory
