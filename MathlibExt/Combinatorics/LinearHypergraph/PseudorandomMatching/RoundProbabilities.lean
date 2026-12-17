/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.TrackerEffects
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tail bounds for the trackers of one nibble round

For an `r`-uniform linear hypergraph `H` with all degrees at most `D` and edge probability
$p = \varepsilon / D$, this file bounds the probability that each of the five tracker
polynomials of `PseudorandomMatching.TrackerLinks` deviates from its mean by more than
$\varepsilon^2$ times its natural scale ($\Psi(S) = \Phi(S)/D$ for coverage, $\Phi(S)$ for the
lost weight, `D` for degrees), using the Kim–Vu inequality (`kimVu_two`). Each bound is
$C \exp(-\lambda + \log |\mathrm{Coin}(H)|)$ under the condition
$1024 r^2 \lambda^2 / \varepsilon^2 \le \sqrt{\text{scale}}$. These are the probabilistic
inputs of the nibble for Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

/-- **The Kim–Vu bound with constant $C$.** A real number $C$ satisfies the Kim–Vu bound when the
following holds. Let $\alpha$ be a finite set of coins, flipped independently, coin $i$ showing $1$
with probability $p_i \in [0, 1]$ and $0$ otherwise; write $t_i$ for its value. Let $J$ be a finite
index set and, for $j \in J$, let $s_j \subseteq \alpha$ with $|s_j| \le 2$ and let $w_j > 0$; put
$Y = \sum_{j \in J} w_j \prod_{i \in s_j} t_i$ and $\mathbb E Y = \sum_{j \in J} w_j \prod_{i \in
s_j} p_i$. For a set $A$ of coins let $E_A = \sum_{j \in J,\ A \subseteq s_j} w_j \prod_{i \in s_j
\setminus A} p_i$ be the expected partial derivative of $Y$ with respect to $A$. Let $B_0, B_1$ be
real numbers with $B_1 \ge 0$, $\mathbb E Y \le B_0$ and $E_A \le B_1$ for every nonempty
$A \subseteq \alpha$. Then for every $\lambda > 1$
$$\mathbb P\bigl(|Y - \mathbb E Y| > 128 \sqrt{\max(B_0, B_1)\, B_1}\, \lambda^2\bigr) \le C
\exp(-\lambda + \log |\alpha|),$$
with the convention $\log 0 = 0$ when $\alpha$ is empty. The Kim–Vu inequality for quadratic
polynomials in coins gives such a $C > 0$.

Source: [J. H. Kim and V. H. Vu, *Concentration of multivariate polynomials and its applications*
(Section 1.2, Main Theorem)][kim2000concentration] (not read; unverified). -/
def KimVuBound (C : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → I) (ι : Type)
    (J : Finset ι) (s : ι → Finset α) (w : ι → ℝ), (∀ j ∈ J, 0 < w j) →
    (∀ j ∈ J, (s j).card ≤ 2) → ∀ B₀ B₁ : ℝ, 0 ≤ B₁ → ieffect p J s w ∅ ≤ B₀ →
    (∀ A : Finset α, A.Nonempty → ieffect p J s w A ≤ B₁) → ∀ lam : ℝ, 1 < lam →
      (randomSubsetLaw p).real {ω | 128 * Real.sqrt (max B₀ B₁ * B₁) * lam ^ 2 <
          |ipoly J s w ω - ieffect p J s w ∅|} ≤
        C * Real.exp (-lam + Real.log (Fintype.card α))

theorem exists_kimVuBound : ∃ C : ℝ, 0 < C ∧ KimVuBound C := kimVu_two

/-- **Sufficient condition for the Kim–Vu conditions.** If $t = \varepsilon^2 T X$ with
$0 < \varepsilon \le 1$, $r \ge 1$, $X \ge 1$, $ab \le 16 r^4 X / \varepsilon^2$,
$b \le 2 r^2 X$, $\lambda > 1$ and $1024 r^2 \lambda^2 / \varepsilon^2 \le \sqrt T$, then
$256 \sqrt{ab}\,\lambda^2 \le \sqrt t$ and $256 b \lambda^2 \le t$. -/
private theorem kv_cond {ε r X T t a b lam : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 1 ≤ r) (hX : 1 ≤ X)
    (ht : t = ε ^ 2 * T * X) (hab : a * b ≤ 16 * r ^ 4 / ε ^ 2 * X)
    (hbX : b ≤ 2 * r ^ 2 * X) (hlam : 1 < lam)
    (hT : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt T) :
    256 * Real.sqrt (a * b) * lam ^ 2 ≤ Real.sqrt t ∧ 256 * b * lam ^ 2 ≤ t := by
  set M := 1024 * r ^ 2 / ε ^ 2 with hM
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ hε2]
    nlinarith
  have hl2 : 1 ≤ lam ^ 2 := by nlinarith
  have hML : 1 ≤ M * lam ^ 2 := by nlinarith
  have hsT : 1 ≤ Real.sqrt T := le_trans hML hT
  have hT0 : 0 ≤ T := by
    by_contra h
    rw [Real.sqrt_eq_zero'.2 (by linarith)] at hsT
    linarith
  have hX0 : 0 ≤ X := by linarith
  have hsq : Real.sqrt t = ε * Real.sqrt T * Real.sqrt X := by
    rw [ht, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
  have hab' : Real.sqrt (a * b) ≤ 4 * r ^ 2 / ε * Real.sqrt X := by
    have h1 : 4 * r ^ 2 / ε * Real.sqrt X = Real.sqrt ((4 * r ^ 2 / ε) ^ 2 * X) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [h1]
    apply Real.sqrt_le_sqrt
    calc a * b ≤ 16 * r ^ 4 / ε ^ 2 * X := hab
      _ = (4 * r ^ 2 / ε) ^ 2 * X := by ring
  have hsX : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  constructor
  · rw [hsq]
    calc 256 * Real.sqrt (a * b) * lam ^ 2 ≤ 256 * (4 * r ^ 2 / ε * Real.sqrt X) * lam ^ 2 := by
          gcongr
      _ = ε * (M * lam ^ 2) * Real.sqrt X := by
          rw [hM]
          field_simp
          ring
      _ ≤ ε * Real.sqrt T * Real.sqrt X := by gcongr
  · have hT' : M * lam ^ 2 ≤ T := by
      have h1 := mul_le_mul hT hT (by positivity) (by positivity)
      rw [Real.mul_self_sqrt hT0] at h1
      nlinarith
    rw [ht]
    calc 256 * b * lam ^ 2 ≤ 256 * (2 * r ^ 2 * X) * lam ^ 2 := by gcongr
      _ = ε ^ 2 * (M * lam ^ 2) * X / 2 := by
          rw [hM]
          field_simp
          ring
      _ ≤ ε ^ 2 * T * X := by
          have := mul_le_mul_of_nonneg_left hT' (by positivity : 0 ≤ ε ^ 2 * X)
          nlinarith [mul_nonneg (mul_nonneg hε2.le hX0) (by linarith : (0 : ℝ) ≤ M * lam ^ 2)]

-- **Union bound over two families, existence form.**
theorem exists_forall_notMem_two {Ω α β : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset α) (t : Finset β) (A : α → Set Ω) (B : β → Set Ω)
    (h : ∑ a ∈ s, μ.real (A a) + ∑ b ∈ t, μ.real (B b) < 1) :
    ∃ ω, (∀ a ∈ s, ω ∉ A a) ∧ (∀ b ∈ t, ω ∉ B b) := by
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_sum_lt_one μ (s.disjSum t) (Sum.elim A B)
    (by rwa [sum_disjSum])
  exact ⟨ω, fun a ha => hω (Sum.inl a) (inl_mem_disjSum.2 ha),
    fun b hb => hω (Sum.inr b) (inr_mem_disjSum.2 hb)⟩

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {r : ℕ}
  {ε D lam C : ℝ}

theorem one_div_ge_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ 1 / ε := by
  rw [le_div_iff₀ hε]
  linarith

theorem sixteen_div_eq {r ε : ℝ} : 16 * r ^ 4 / ε ^ 2 = 16 * r ^ 4 * (1 / ε) ^ 2 := by ring

theorem pow_mul_pow_le {u r : ℝ} (hu : 1 ≤ u) (hr : 1 ≤ r) {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 2) :
    r ^ i * u ^ j ≤ r ^ 4 * u ^ 2 :=
  mul_le_mul (pow_le_pow_right₀ hr hi) (pow_le_pow_right₀ hu hj) (by positivity) (by positivity)

theorem M_ge_one {r ε lam : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1) (hlam : 1 < lam) :
    1 ≤ 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 := by
  have h1 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have h2 : 1 ≤ lam ^ 2 := one_le_pow₀ hlam.le
  have h3 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have h4 : 0 < ε ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h4]
  nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]

theorem pos_of_M_le_sqrt {r ε lam T : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hlam : 1 < lam) (hT : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt T) : 0 < T :=
  Real.sqrt_pos.1 (lt_of_lt_of_le one_pos ((M_ge_one hr hε hε1 hlam).trans hT))

section Probabilities

variable (hC : KimVuBound C) (hr2 : 2 ≤ r) (hr : ∀ e ∈ H, e.card = r) (hε : 0 < ε)
  (hε1 : ε ≤ 1 / 2) (hD1 : 1 ≤ D) (hlam : 1 < lam)

include hC hr2 hr hε hε1 hD1 hlam

omit [Fintype V] [DecidableEq V] hC hr2 hr hlam in
theorem round_p_facts : 0 ≤ ε / D ∧ ε / D < 1 ∧ ε / D * D = ε ∧ ε / D ≤ ε := by
  have hD0 : 0 < D := by linarith
  refine ⟨by positivity, ?_, by field_simp, ?_⟩
  · rw [div_lt_one hD0]
    linarith
  · rw [div_le_iff₀ hD0]
    nlinarith

theorem prob_covLin_le (S : Finset V)
    (hS : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt (setWeight H S / D)) :
    (roundLaw H (ε / D) D).real {ω | ε ^ 2 * (setWeight H S / D) <
      |covLin H S ω - ε / D * setWeight H S|} ≤
      C * Real.exp (-lam + Real.log (Fintype.card (Coin H))) := by
  obtain ⟨hp0, hp1, hpD, -⟩ := round_p_facts hε hε1 hD1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hu := one_div_ge_one hε (by linarith)
  have hmean := covLin_mean (H := H) (D := D) hp0 hp1 S
  have hcond := kv_cond (X := 1) (T := setWeight H S / D) (t := ε ^ 2 * (setWeight H S / D))
    (a := 1 / ε) (b := r) hε
    (by linarith) hr1 le_rfl (by ring)
    (by
      rw [sixteen_div_eq]
      have h := pow_mul_pow_le hu hr1 (i := 1) (j := 1) (by norm_num) (by norm_num)
      nlinarith [h, (by positivity : (0 : ℝ) ≤ r ^ 4 * (1 / ε) ^ 2)])
    (by nlinarith) hlam hS
  have hT : 0 < setWeight H S / D := pos_of_M_le_sqrt hr1 hε (by linarith) hlam hS
  have key := kimVu_tail hC (coinProb H (ε / D) D) (covJ H S) (fun e => {Sum.inl e})
    (fun e => ((S ∩ e.1).card : ℝ))
    (fun e he => by exact_mod_cast card_pos.2 (mem_filter.1 he).2)
    (fun e _ => by rw [card_singleton]; omega)
    (t := ε ^ 2 * (setWeight H S / D)) (a := 1 / ε) (b := r) (by positivity) (by positivity)
    (by positivity) (by rw [hmean]; exact le_of_eq (by field_simp))
    (fun A hA => covLin_effect_le hr S hA) hlam (by simpa using hcond.1) (by simpa using hcond.2)
  rw [hmean] at key
  exact key

theorem prob_covQuad_le (hH : IsLinear H) (hD : ∀ v, (degree H v : ℝ) ≤ D) (S : Finset V)
    (hS : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt (setWeight H S / D)) :
    (roundLaw H (ε / D) D).real {ω | ε ^ 2 * (setWeight H S / D) <
      |covQuad H S ω - ieffect (coinProb H (ε / D) D) ((covJ H S).sigma fun e => otherCoins H e.1)
        (fun j => {Sum.inl j.1, j.2}) (fun j => ((S ∩ j.1.1).card : ℝ)) ∅|} ≤
      C * Real.exp (-lam + Real.log (Fintype.card (Coin H))) := by
  obtain ⟨hp0, hp1, hpD, -⟩ := round_p_facts hε hε1 hD1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hu := one_div_ge_one hε (by linarith)
  have hcond := kv_cond (X := 1) (T := setWeight H S / D) (t := ε ^ 2 * (setWeight H S / D))
    (a := r) (b := 2 * r ^ 2) hε
    (by linarith) hr1 le_rfl (by ring)
    (by
      rw [sixteen_div_eq]
      have h := pow_mul_pow_le hu hr1 (i := 3) (j := 0) (by norm_num) (by norm_num)
      nlinarith [h, (by positivity : (0 : ℝ) ≤ r ^ 4 * (1 / ε) ^ 2)])
    (by nlinarith) hlam hS
  have hmean := covQuad_mean_le (D := D) hH hr hp0 hp1 hD S
  rw [hpD] at hmean
  exact kimVu_tail hC (coinProb H (ε / D) D) ((covJ H S).sigma fun e => otherCoins H e.1)
    (fun j => {Sum.inl j.1, j.2}) (fun j => ((S ∩ j.1.1).card : ℝ))
    (fun j hj => by exact_mod_cast card_pos.2 (mem_filter.1 (mem_sigma.1 hj).1).2)
    (fun j _ => card_le_two)
    (t := ε ^ 2 * (setWeight H S / D)) (a := r) (b := 2 * r ^ 2) (by
      have := pos_of_M_le_sqrt hr1 hε (by linarith) hlam hS
      positivity) (by positivity) (by positivity)
    (hmean.trans (le_of_eq (by field_simp)))
    (fun A hA => covQuad_effect_le hH hr (by omega) hp0 hp1 (by rw [hpD]; linarith) hD
      (by linarith) S hA) hlam (by simpa using hcond.1) (by simpa using hcond.2)

theorem prob_survLin_le (hH : IsLinear H) (hD : ∀ v, (degree H v : ℝ) ≤ D) (S : Finset V)
    (hS : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt (setWeight H S / D)) :
    (roundLaw H (ε / D) D).real {ω | ε ^ 2 * setWeight H S <
      |survLin H S ω - ieffect (coinProb H (ε / D) D)
        ((covJ H S).sigma fun e => hitCoinsOf H e.1) (fun j => {j.2})
        (fun j => ((S ∩ j.1.1).card : ℝ)) ∅|} ≤
      C * Real.exp (-lam + Real.log (Fintype.card (Coin H))) := by
  obtain ⟨hp0, hp1, hpD, hpε⟩ := round_p_facts hε hε1 hD1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hu := one_div_ge_one hε (by linarith)
  have hD0 : 0 < D := by linarith
  have hT : 0 < setWeight H S / D := pos_of_M_le_sqrt hr1 hε (by linarith) hlam hS
  have hW : 0 < setWeight H S := by
    have := mul_pos hT hD0
    rwa [div_mul_cancel₀ _ hD0.ne'] at this
  have hcond := kv_cond (X := D) (T := setWeight H S / D) (t := ε ^ 2 * setWeight H S)
    (a := 2 * r * (1 / ε)) (b := r * (r * D)) hε (by linarith) hr1 hD1
    (by field_simp)
    (by
      rw [sixteen_div_eq]
      have h1 : 2 * r * (1 / ε) * (r * (r * D)) = (2 * r ^ 3 * (1 / ε)) * D := by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ hD0.le
      have h := pow_mul_pow_le hu hr1 (i := 3) (j := 1) (by norm_num) (by norm_num)
      nlinarith [h, (by positivity : (0 : ℝ) ≤ r ^ 4 * (1 / ε) ^ 2)])
    (by nlinarith) hlam hS
  have hmean := survLin_mean_le (D := D) hH (by omega) hr hp0 hp1 hD S
  rw [hpD] at hmean
  exact kimVu_tail hC (coinProb H (ε / D) D) ((covJ H S).sigma fun e => hitCoinsOf H e.1)
    (fun j => {j.2}) (fun j => ((S ∩ j.1.1).card : ℝ))
    (fun j hj => by exact_mod_cast card_pos.2 (mem_filter.1 (mem_sigma.1 hj).1).2)
    (fun j _ => by rw [card_singleton]; omega)
    (t := ε ^ 2 * setWeight H S) (a := 2 * r * (1 / ε)) (b := r * (r * D)) (by positivity)
    (by positivity) (by positivity)
    (hmean.trans (by
      have h1 : 2 * r * (1 / ε) * (ε ^ 2 * setWeight H S) = (2 * r * ε) * setWeight H S := by
        field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ hW.le
      nlinarith))
    (fun A hA => survLin_effect_le hr (by omega) hD S hA) hlam hcond.1 hcond.2

theorem prob_degLin_le (hH : IsLinear H) (hD : ∀ v, (degree H v : ℝ) ≤ D) (v : V)
    (hDl : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt D) :
    (roundLaw H (ε / D) D).real {ω | ε ^ 2 * D <
      |degLin H v ω - ieffect (coinProb H (ε / D) D)
        ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v)) (fun j => {j.2})
        (fun _ => 1) ∅|} ≤
      C * Real.exp (-lam + Real.log (Fintype.card (Coin H))) := by
  obtain ⟨hp0, hp1, hpD, -⟩ := round_p_facts hε hε1 hD1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hu := one_div_ge_one hε (by linarith)
  have hD0 : 0 < D := by linarith
  have hcond := kv_cond (X := 1) (T := D) (t := ε ^ 2 * D) (a := r * (1 / ε)) (b := r) hε
    (by linarith) hr1 le_rfl (by ring)
    (by
      rw [sixteen_div_eq]
      have h := pow_mul_pow_le hu hr1 (i := 2) (j := 1) (by norm_num) (by norm_num)
      nlinarith [h, (by positivity : (0 : ℝ) ≤ r ^ 4 * (1 / ε) ^ 2)])
    (by nlinarith) hlam hDl
  have hmean := degLin_mean_le (D := D) hH hr hp0 hp1 hD v
  rw [hpD] at hmean
  exact kimVu_tail hC (coinProb H (ε / D) D)
    ((degJ H v).sigma fun e => meetCoins H e.1 (e.1.erase v)) (fun j => {j.2}) (fun _ => 1)
    (fun _ _ => one_pos) (fun j _ => by rw [card_singleton]; omega)
    (t := ε ^ 2 * D) (a := r * (1 / ε)) (b := r) (by positivity) (by positivity) (by positivity)
    (hmean.trans (by
      have h1 : (r : ℝ) * (1 / ε) * (ε ^ 2 * D) = (r * ε) * D := by field_simp
      rw [h1]
      have h2 : ((r : ℝ) - 1) * ε ≤ r * ε := by nlinarith
      have h3 : 0 ≤ ((r : ℝ) - 1) * ε := by nlinarith
      calc (degree H v : ℝ) * (((r : ℝ) - 1) * ε) ≤ D * (((r : ℝ) - 1) * ε) :=
            mul_le_mul_of_nonneg_right (hD v) h3
        _ ≤ D * (r * ε) := mul_le_mul_of_nonneg_left h2 hD0.le
        _ = r * ε * D := by ring))
    (fun A hA => degLin_effect_le hH hr (by omega) v hA) hlam hcond.1 hcond.2

theorem prob_degQuad_le (hH : IsLinear H) (hD : ∀ v, (degree H v : ℝ) ≤ D) (v : V)
    (hDl : 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt D) :
    (roundLaw H (ε / D) D).real {ω | ε ^ 2 * D <
      |degQuad H v ω - ieffect (coinProb H (ε / D) D)
        ((degJ H v).sigma fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
        (fun j => {j.2.1, j.2.2}) (fun _ => 1 / 2) ∅|} ≤
      C * Real.exp (-lam + Real.log (Fintype.card (Coin H))) := by
  obtain ⟨hp0, hp1, hpD, -⟩ := round_p_facts hε hε1 hD1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hu := one_div_ge_one hε (by linarith)
  have hD0 : 0 < D := by linarith
  have hcond := kv_cond (X := 1) (T := D) (t := ε ^ 2 * D) (a := r ^ 2) (b := r ^ 2) hε
    (by linarith) hr1 le_rfl (by ring)
    (by
      rw [sixteen_div_eq]
      have h := pow_mul_pow_le hu hr1 (i := 4) (j := 0) (by norm_num) (by norm_num)
      nlinarith [h, (by positivity : (0 : ℝ) ≤ r ^ 4 * (1 / ε) ^ 2)])
    (by nlinarith) hlam hDl
  have hmean := degQuad_mean_le (D := D) hH hr hp0 hp1 hD v
  rw [hpD] at hmean
  exact kimVu_tail hC (coinProb H (ε / D) D)
    ((degJ H v).sigma fun e => (meetCoins H e.1 (e.1.erase v)).offDiag)
    (fun j => {j.2.1, j.2.2}) (fun _ => 1 / 2)
    (fun _ _ => by norm_num) (fun j _ => card_le_two)
    (t := ε ^ 2 * D) (a := r ^ 2) (b := r ^ 2) (by positivity) (by positivity) (by positivity)
    (hmean.trans (by
      have h3 : 0 ≤ (((r : ℝ) - 1) * ε) ^ 2 / 2 := by positivity
      have h4 : (((r : ℝ) - 1) * ε) ^ 2 / 2 ≤ r ^ 2 * ε ^ 2 := by nlinarith
      calc (degree H v : ℝ) * ((((r : ℝ) - 1) * ε) ^ 2 / 2)
          ≤ D * ((((r : ℝ) - 1) * ε) ^ 2 / 2) := mul_le_mul_of_nonneg_right (hD v) h3
        _ ≤ D * (r ^ 2 * ε ^ 2) := mul_le_mul_of_nonneg_left h4 hD0.le
        _ = r ^ 2 * (ε ^ 2 * D) := by ring))
    (fun A hA => degQuad_effect_le hH hr (by omega) hp0 hp1 (by rw [hpD]; linarith) hD
      (by linarith) v hA) hlam hcond.1 hcond.2

end Probabilities

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
