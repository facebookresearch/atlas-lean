/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset Real Filter Topology

private lemma bestError {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (a : X → I → ℝ) (g f : X → I) (hg : ∀ x i, a x i ≤ a x (g x)) :
    (∑ x, ∑ i, if g x=i then 0 else a x i) ≤ ∑ x, ∑ i, if f x=i then 0 else a x i := by
  classical
  have point (x : X) (j : I) : (∑ i, if j=i then 0 else a x i) = (∑ i,a x i)-a x j := by
    have h (i : I) : (if j=i then 0 else a x i) = a x i - (if j=i then a x i else 0) := by
      split_ifs <;> simp_all
    simp_rw [h];rw [sum_sub_distrib];simp
  exact sum_le_sum fun x _ => by rw [point,point];exact sub_le_sub_left (hg x _) _

/-- **Maximum likelihood keeps an existing MAP error exponent under bounded prior weights.**
Let $I$ be a finite set of hypotheses with weights $\pi_i$ satisfying $0 < l \le \pi_i \le u$.
For each length $n$, let $X_n$ be a finite observation set with nonnegative scores
$P_n(x, i)$. Let $\mathrm{ml}_n$ be a decoder maximizing $P_n(x, i)$ over $i$ for each $x$, and
$\mathrm{mp}_n$ one maximizing $\pi_i P_n(x, i)$. For a decoder $g$ define the weighted
misclassification sum $R_n(g) = \sum_{x} \sum_{i \ne g(x)} \pi_i P_n(x, i)$. Then for every $n$,
$R_n(\mathrm{mp}) \le R_n(\mathrm{ml}) \le (u/l)\, R_n(\mathrm{mp})$. If moreover
$R_n(\mathrm{mp}) > 0$ for every $n$, then
$(\log R_n(\mathrm{ml}) - \log R_n(\mathrm{mp}))/n \to 0$. Neither the weights nor the scores
need sum to one; when $\pi$ is a prior and each $P_n(\cdot, i)$ a probability law, $R_n(g)$ is
the average error probability of $g$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.29(b), p. 337, asks if likelihood decoding has
the MAP exponent from part (a). The finite-alphabet comparison is derived here; it transfers
an existing MAP exponent to likelihood decoding, not its existence, and the pairwise Chernoff
formula is not reproved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem likelihood_prior_exponent_equivalence {I : Type*} [Fintype I] [DecidableEq I]
    {X : ℕ → Type*} [∀ n, Fintype (X n)] (π : I → ℝ) {l u : ℝ} (hl : 0 < l)
    (hu : l ≤ u) (bound : ∀ i, l ≤ π i ∧ π i ≤ u)
    (P : ∀ n, X n → I → ℝ) (pos : ∀ n x i, 0 ≤ P n x i)
    (ml mp : ∀ n, X n → I) (best : ∀ n x i, P n x i ≤ P n x (ml n x))
    (mapBest : ∀ n x i, π i * P n x i ≤ π (mp n x) * P n x (mp n x)) :
    let R := fun (g : ∀ n, X n → I) (n : ℕ) =>
      ∑ x, ∑ i, if g n x=i then 0 else π i * P n x i
    (∀ n, R mp n ≤ R ml n ∧ R ml n ≤ (u/l)*R mp n) ∧
      ((∀ n, 0 < R mp n) → Tendsto (fun n => (log (R ml n)-log (R mp n))/(n:ℝ)) atTop (𝓝 0)) := by
  classical
  intro R
  have comp (n : ℕ) : R mp n ≤ R ml n ∧ R ml n ≤ (u/l)*R mp n := by
    refine ⟨bestError (fun x i => π i*P n x i) (mp n) (ml n) (mapBest n),?_⟩
    let B := fun (g : X n → I) => ∑ x, ∑ i, if g x=i then 0 else P n x i
    have sandwich (g : ∀ n, X n → I) : l*B (g n) ≤ R g n ∧ R g n ≤ u*B (g n) := by
      dsimp only [B,R];simp only [mul_sum];constructor <;> apply sum_le_sum <;> intro x _ <;>
        apply sum_le_sum <;> intro i _ <;> split_ifs
      all_goals first
      | simp only [mul_zero,le_refl]
      | exact mul_le_mul_of_nonneg_right (bound i).1 (pos n x i)
      | exact mul_le_mul_of_nonneg_right (bound i).2 (pos n x i)
    have opt : B (ml n) ≤ B (mp n) := bestError (P n) _ _ (best n)
    have h := (sandwich ml).2.trans (mul_le_mul_of_nonneg_left opt (hl.le.trans hu))
    have z := mul_le_mul_of_nonneg_left (sandwich mp).1 (div_nonneg (hl.le.trans hu) hl.le)
    exact h.trans (by convert z using 1;field_simp)
  refine ⟨comp,?_⟩
  intro nonzero
  have zlim : Tendsto (fun n : ℕ => log (u/l)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ zlim
  · exact Eventually.of_forall fun n => div_nonneg
      (sub_nonneg.mpr (log_le_log (nonzero n) (comp n).1)) (Nat.cast_nonneg n)
  · apply Eventually.of_forall;intro n
    have h := log_le_log ((nonzero n).trans_le (comp n).1) (comp n).2
    rw [log_mul (div_pos (hl.trans_le hu) hl).ne' (nonzero n).ne'] at h
    exact div_le_div_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg n)

end InformationTheory
