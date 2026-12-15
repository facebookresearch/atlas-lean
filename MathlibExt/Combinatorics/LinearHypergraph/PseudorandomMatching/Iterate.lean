/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.RoundLemma
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Iterating the nibble

Starting from an `r`-uniform linear hypergraph `H` with all degrees at most `D₀`, `T` rounds of
the nibble (`round_lemma`) with a fixed $\varepsilon$ produce a matching `M ⊆ H` that covers, in
every set `S` of a given family, at least
$\varepsilon (1 - (r+2)\varepsilon) \sum_{j < T} \Phi(S) \gamma^j / (D_0 \beta^j)$ vertices,
where $\beta = 1 - (r-1)\varepsilon + 2 r^2 \varepsilon^2$ (`capFactor`) bounds the shrinking
of the degree cap and $\gamma = 1 - r\varepsilon - 2\varepsilon^2$ (`weightFactor`) the shrinking
of the weights $\Phi(S)$. This is `nibble_iterate`, for the nibble behind Corollary 4.3 of
D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

-- **Degree-cap factor of a round.** $\beta = 1 - (r-1)\varepsilon + 2 r^2 \varepsilon^2$.
noncomputable def capFactor (r : ℕ) (ε : ℝ) : ℝ :=
  1 - ((r : ℝ) - 1) * ε + 2 * r ^ 2 * ε ^ 2

-- **Weight factor of a round.** $\gamma = 1 - r\varepsilon - 2\varepsilon^2$.
noncomputable def weightFactor (r : ℕ) (ε : ℝ) : ℝ :=
  1 - r * ε - 2 * ε ^ 2

/-- **The degree cap shrinks by at most `capFactor`.** For `r ≥ 2`,
$0 < \varepsilon \le 1/(2r)$ and $D \ge 1/\varepsilon^2$,
$(1 - \varepsilon/D)^{(r-1)(D-1)} + r^2 \varepsilon^2 \le 1 - (r-1)\varepsilon
+ 2 r^2 \varepsilon^2$. -/
private theorem rpow_add_le_capFactor {r : ℕ} (hr2 : 2 ≤ r) {ε D : ℝ} (hε : 0 < ε)
    (hεr : ε ≤ 1 / (2 * r)) (hD : 1 / ε ^ 2 ≤ D) :
    (1 - ε / D) ^ (((r : ℝ) - 1) * (D - 1)) + r ^ 2 * ε ^ 2 ≤ capFactor r ε := by
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hεr' : 2 * r * ε ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hεr
    linarith
  have hε1 : ε ≤ 1 / 4 := by nlinarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hD1 : 1 ≤ D := le_trans (by rw [le_div_iff₀ hε2]; nlinarith) hD
  have hD0 : 0 < D := by linarith
  have hinv : 1 / D ≤ ε ^ 2 := by
    rw [div_le_iff₀ hD0]
    rw [div_le_iff₀ hε2] at hD
    linarith
  set p := ε / D with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hD0]
    linarith
  set y := ((r : ℝ) - 1) * (D - 1) with hy
  have hy0 : 0 ≤ y := by nlinarith
  have h1p : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hpow : (1 - p) ^ y ≤ Real.exp (-(p * y)) := by
    calc (1 - p) ^ y ≤ Real.exp (-p) ^ y := Real.rpow_le_rpow (by linarith) h1p hy0
      _ = Real.exp (-(p * y)) := by rw [← Real.exp_mul]; ring_nf
  set x := p * y with hxdef
  have hx : x = ((r : ℝ) - 1) * ε * (1 - 1 / D) := by
    rw [hxdef, hp, hy]
    field_simp
  have hx0 : 0 ≤ x := by
    rw [hx]
    have : 1 / D ≤ 1 := by rw [div_le_one hD0]; exact hD1
    have h2 : 0 ≤ ((r : ℝ) - 1) * ε := by nlinarith
    nlinarith
  have hxle : x ≤ ((r : ℝ) - 1) * ε := by
    rw [hx]
    have h2 : 0 ≤ ((r : ℝ) - 1) * ε := by nlinarith
    have : 0 ≤ 1 / D := by positivity
    nlinarith
  have hxge : ((r : ℝ) - 1) * ε * (1 - ε ^ 2) ≤ x := by
    rw [hx]
    have h2 : 0 ≤ ((r : ℝ) - 1) * ε := by nlinarith
    nlinarith
  have hx1 : |-x| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg hx0]
    nlinarith
  have hexp : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le hx1
    rw [neg_sq] at this
    linarith [(abs_le.1 this).2]
  have hsq : x ^ 2 ≤ (((r : ℝ) - 1) * ε) ^ 2 := pow_le_pow_left₀ hx0 hxle 2
  unfold capFactor
  have hkey : ((r : ℝ) - 1) * ε * ε ^ 2 + (((r : ℝ) - 1) * ε) ^ 2 + r ^ 2 * ε ^ 2 ≤
      2 * r ^ 2 * ε ^ 2 := by nlinarith
  nlinarith

theorem setWeight_nonneg {V : Type} [DecidableEq V] (H : Finset (Finset V)) (S : Finset V) :
    0 ≤ setWeight H S :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem setWeight_mono {V : Type} [DecidableEq V] {H H' : Finset (Finset V)} (h : H' ⊆ H)
    (S : Finset V) : setWeight H' S ≤ setWeight H S :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.cast_nonneg _

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {r : ℕ}
  {ε lam C D₀ : ℝ}

omit [DecidableEq V] in
theorem card_coin (H : Finset (Finset V)) :
    Fintype.card (Coin H) = H.card + Fintype.card V := by
  rw [Fintype.card_sum, Fintype.card_coe]

-- **Iterating the nibble.** Let `C ≥ 0` be a Kim–Vu constant, `H` an `r`-uniform linear hypergraph
-- (`r ≥ 2`) with all degrees at most `D₀`, $0 < \varepsilon \le 1/(8r)$, `λ > 1`, `F` a family of
-- vertex sets and `T` a number of rounds. Write $\beta$ = `capFactor r ε` and $\gamma$ =
-- `weightFactor r ε`. Suppose that for every `i < T`: $1/\varepsilon^2 \le D_0\beta^i$, $1024 r^2
-- \lambda^2/\varepsilon^2 \le \sqrt{D_0 \beta^i}$, and $1024 r^2 \lambda^2/\varepsilon^2 \le
-- \sqrt{\Phi_H(S)\gamma^i/(D_0\beta^i)}$ for every `S ∈ F`; and that $(2|V| + 3|F|)\, C
-- \exp(-\lambda + \log(|H| + |V|)) < 1$. Then for every `i ≤ T` there are a subhypergraph `Hᵢ ⊆ H`
-- and a matching `Mᵢ ⊆ H`, with every edge of `Hᵢ` disjoint from every edge of `Mᵢ`, all degrees of
-- `Hᵢ` at most $D_0\beta^i$, $\Phi_{H_i}(S) \ge \Phi_H(S)\gamma^i$ and $|S \cap V(M_i)| \ge
-- \varepsilon(1 - (r+2)\varepsilon) \sum_{j < i} \Phi_H(S)\gamma^j/(D_0\beta^j)$ for every `S ∈ F`.
theorem nibble_iterate (hC : KimVuBound C) (hC0 : 0 ≤ C) (hH : IsLinear H) (hr2 : 2 ≤ r)
    (hr : ∀ e ∈ H, e.card = r) (hε : 0 < ε) (hεr : ε ≤ 1 / (8 * r)) (hlam : 1 < lam)
    (hD : ∀ v, (degree H v : ℝ) ≤ D₀) (F : Finset (Finset V)) (T : ℕ)
    (hcap : ∀ i < T, 1 / ε ^ 2 ≤ D₀ * capFactor r ε ^ i)
    (hDl : ∀ i < T, 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤ Real.sqrt (D₀ * capFactor r ε ^ i))
    (hF : ∀ S ∈ F, ∀ i < T, 1024 * r ^ 2 / ε ^ 2 * lam ^ 2 ≤
      Real.sqrt (setWeight H S * weightFactor r ε ^ i / (D₀ * capFactor r ε ^ i)))
    (hcount : (2 * Fintype.card V + 3 * F.card : ℝ) *
      (C * Real.exp (-lam + Real.log (H.card + Fintype.card V))) < 1) :
    ∀ i ≤ T, ∃ Hᵢ Mᵢ : Finset (Finset V), Hᵢ ⊆ H ∧ Mᵢ ⊆ H ∧
      (Mᵢ : Set (Finset V)).PairwiseDisjoint id ∧ (∀ e ∈ Hᵢ, ∀ f ∈ Mᵢ, Disjoint e f) ∧
      (∀ v, (degree Hᵢ v : ℝ) ≤ D₀ * capFactor r ε ^ i) ∧
      (∀ S ∈ F, setWeight H S * weightFactor r ε ^ i ≤ setWeight Hᵢ S) ∧
      (∀ S ∈ F, ε * (1 - (r + 2) * ε) * ∑ j ∈ range i,
        setWeight H S * weightFactor r ε ^ j / (D₀ * capFactor r ε ^ j) ≤
        ((S ∩ Mᵢ.biUnion id).card : ℝ)) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hεr8 : 8 * r * ε ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hεr
    linarith
  have hε1 : ε ≤ 1 / 16 := by nlinarith
  have hγ0 : 0 ≤ weightFactor r ε := by unfold weightFactor; nlinarith
  have hcov0 : 0 ≤ 1 - ((r : ℝ) + 2) * ε := by nlinarith
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨H, ∅, subset_refl _, empty_subset _, by simp, by simp, fun v => by simpa using hD v,
      fun S _ => by simp, fun S _ => by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨Hᵢ, Mᵢ, hHsub, hMsub, hMpd, hdisj, hdeg, hwt, hcovr⟩ := ih (by omega)
    have hiT : i < T := by omega
    set Dc := D₀ * capFactor r ε ^ i with hDc
    have hcapi := hcap i hiT
    have hε2 : 0 < ε ^ 2 := by positivity
    have hDc1 : 1 ≤ Dc := le_trans (by rw [le_div_iff₀ hε2]; nlinarith) hcapi
    have hDc0 : 0 < Dc := by linarith
    have hcnt : (2 * Fintype.card V + 3 * F.card : ℝ) *
        (C * Real.exp (-lam + Real.log (Fintype.card (Coin Hᵢ)))) < 1 := by
      refine lt_of_le_of_lt ?_ hcount
      have hlog : Real.log (Fintype.card (Coin Hᵢ)) ≤ Real.log (H.card + Fintype.card V) := by
        rw [card_coin]
        rcases Nat.eq_zero_or_pos (Hᵢ.card + Fintype.card V) with h0 | hpos
        · rw [h0, Nat.cast_zero, Real.log_zero]
          exact_mod_cast Real.log_natCast_nonneg (H.card + Fintype.card V)
        · refine Real.log_le_log (by exact_mod_cast hpos) ?_
          exact_mod_cast Nat.add_le_add_right (card_le_card hHsub) _
      gcongr
    obtain ⟨ω, hωdeg, hωcov, hωwt⟩ := round_lemma hC (hH.mono hHsub) hr2
      (fun e he => hr e (hHsub he)) hε (by linarith) hDc1 hdeg hlam (hDl i hiT) F
      (fun S hS => (hF S hS i hiT).trans (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (hwt S hS) hDc0.le))) hcnt
    set Sel := selOf Hᵢ ω
    set Q := firedOf Hᵢ ω
    set RM := roundMatching Sel Q
    have hRMsub : RM ⊆ Hᵢ := (roundMatching_subset Sel Q).trans (selOf_subset ω)
    have hcross : ∀ e ∈ Mᵢ, ∀ f ∈ RM, Disjoint f e := fun e he f hf => hdisj f (hRMsub hf) e he
    refine ⟨survivors Hᵢ Sel Q, Mᵢ ∪ RM, (survivors_subset _ _ _).trans hHsub,
      union_subset hMsub (hRMsub.trans hHsub),
      pairwiseDisjoint_union hMpd (roundMatching_pairwiseDisjoint Sel Q) hcross,
      fun e he f hf => ?_, fun v => ?_, fun S hS => ?_, fun S hS => ?_⟩
    · rcases mem_union.1 hf with hf | hf
      · exact hdisj e (survivors_subset _ _ _ he) f hf
      · exact disjoint_of_mem_survivors_of_mem_roundMatching he hf
    · have h1 := hωdeg v
      have h2 := rpow_add_le_capFactor hr2 hε (by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hεr
        linarith) hcapi
      calc (degree (survivors Hᵢ Sel Q) v : ℝ) ≤
            Dc * ((1 - ε / Dc) ^ (((r : ℝ) - 1) * (Dc - 1)) + r ^ 2 * ε ^ 2) := h1
        _ ≤ Dc * capFactor r ε := mul_le_mul_of_nonneg_left h2 hDc0.le
        _ = D₀ * capFactor r ε ^ (i + 1) := by rw [hDc, pow_succ]; ring
    · have h1 := hωwt S hS
      have hεD : ε / Dc ≤ ε ^ 2 := by
        rw [div_le_iff₀ hDc0]
        rw [div_le_iff₀ hε2] at hcapi
        nlinarith
      have hw0 := setWeight_nonneg Hᵢ S
      have h2 : setWeight Hᵢ S * weightFactor r ε ≤
          setWeight Hᵢ S * (1 - ε / Dc - r * ε - ε ^ 2) := by
        unfold weightFactor
        exact mul_le_mul_of_nonneg_left (by linarith) hw0
      calc setWeight H S * weightFactor r ε ^ (i + 1)
          = setWeight H S * weightFactor r ε ^ i * weightFactor r ε := by rw [pow_succ]; ring
        _ ≤ setWeight Hᵢ S * weightFactor r ε := mul_le_mul_of_nonneg_right (hwt S hS) hγ0
        _ ≤ _ := h2.trans h1
    · have hcard : ((S ∩ (Mᵢ ∪ RM).biUnion id).card : ℝ) =
          ((S ∩ Mᵢ.biUnion id).card : ℝ) + ∑ e ∈ RM, ((S ∩ e).card : ℝ) := by
        rw [card_inter_biUnion_union S hcross, Nat.cast_add,
          card_inter_biUnion_eq_sum S (roundMatching_pairwiseDisjoint Sel Q), Nat.cast_sum]
      rw [hcard, sum_range_succ, mul_add]
      have h1 := hωcov S hS
      have h2 : ε * (1 - ((r : ℝ) + 2) * ε) *
          (setWeight H S * weightFactor r ε ^ i / (D₀ * capFactor r ε ^ i)) ≤
          ε * (setWeight Hᵢ S / Dc) * (1 - (r + 2) * ε) := by
        rw [← hDc]
        have h3 : setWeight H S * weightFactor r ε ^ i / Dc ≤ setWeight Hᵢ S / Dc :=
          div_le_div_of_nonneg_right (hwt S hS) hDc0.le
        have h4 : 0 ≤ ε * (1 - ((r : ℝ) + 2) * ε) := mul_nonneg hε.le hcov0
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
      linarith [hcovr S hS]

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
