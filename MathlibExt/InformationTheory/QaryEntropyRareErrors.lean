/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Normalized q-ary entropy for rare errors

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3, Proposition 3.3.8, p. 66, states the order estimate for
small positive error probabilities. Its bounds (3.32)–(3.33), p. 67, also imply the ratio-one
limit for fixed $q$. Here that limit is proved using an explicit remainder bound in nats and
normalization by $\ln q$.
-/

namespace InformationTheory

open Real Set Filter Asymptotics
open scoped Topology

-- The contribution of the other terms to the entropy in nats is nonnegative and O(p).
private lemma qaryEntropy_bounds {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    p * log (1 / p) ≤ qaryEntropy q p ∧
      qaryEntropy q p ≤ p * log (1 / p) + p * (log ((q : ℝ) - 1) + 1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h₀ := mul_nonneg hp.1 (log_nonneg (show 1 ≤ (q : ℝ) - 1 by linarith))
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2)
    (log_nonpos (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1))
  have h₂ := self_sub_one_le_mul_log (sub_nonneg.mpr hp.2)
  rw [MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq, one_div, log_inv]
  constructor <;> linarith

/-- **Leading term of q-ary entropy at zero.** For each fixed integer $q ≥ 2$, the ratio of
base-$q$ entropy to $p\log_q(1/p)$ tends to one as $p$ tends to zero through positive values.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3, Proposition 3.3.8, p. 66, for the order estimate, and the
bounds (3.32)–(3.33) in its proof, p. 67, which give the ratio limit. -/
public theorem tendsto_normalized_qaryEntropy_div_rare_term {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun p : ℝ ↦ (qaryEntropy q p / log q) / (p * log (1 / p) / log q))
      (𝓝[>] 0) (𝓝 1) := by
  let C := log ((q : ℝ) - 1) + 1
  have hlogq : 0 < log q := log_pos (by exact_mod_cast (show 1 < q by omega))
  have hlog : Tendsto (fun p : ℝ ↦ log (1 / p)) (𝓝[>] 0) atTop := by
    simpa only [one_div, log_inv, Function.comp_def] using tendsto_neg_atBot_atTop.comp
      tendsto_log_nhdsGT_zero
  have hlim : Tendsto (fun p : ℝ ↦ 1 + C / log (1 / p)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C)).div_atTop hlog |>.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 1)) hlim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp
    have hl : 0 < log (1 / p) := by rw [one_div, log_inv]; exact neg_pos.mpr (log_neg hp.1 hp.2)
    rw [div_div_div_cancel_right₀ hlogq.ne', le_div_iff₀ (mul_pos hp.1 hl), one_mul]
    exact (qaryEntropy_bounds hq ⟨hp.1.le, hp.2.le⟩).1
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp
    have hl : 0 < log (1 / p) := by rw [one_div, log_inv]; exact neg_pos.mpr (log_neg hp.1 hp.2)
    rw [div_div_div_cancel_right₀ hlogq.ne', div_le_iff₀ (mul_pos hp.1 hl)]
    calc qaryEntropy q p ≤ p * log (1 / p) + p * C := (qaryEntropy_bounds hq ⟨hp.1.le, hp.2.le⟩).2
      _ = _ := by field_simp

/-- **Order of q-ary entropy for rare errors.** For every fixed alphabet size $q ≥ 2$,
$H_q(p)=\Theta(p\log_q(1/p))$ as $p\to0^+$, where $H_q$ denotes entropy in base $q$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3, Proposition 3.3.8, p. 66. -/
public theorem normalized_qaryEntropy_isTheta_rare_term {q : ℕ} (hq : 2 ≤ q) :
    (fun p : ℝ ↦ qaryEntropy q p / log q) =Θ[𝓝[>] 0] (fun p ↦ p * log (1 / p) / log q) :=
  (isEquivalent_of_tendsto_one (tendsto_normalized_qaryEntropy_div_rare_term hq)).isTheta

end InformationTheory
