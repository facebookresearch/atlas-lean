/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.PathwiseSuperhedging
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.OuterMeasure.Defs

/-! # Normalization and the covering argument for pathwise outer price -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace PathwiseSuperhedging

variable {T : ℝ≥0} {d : ℕ}

/-- The price of a nonnegative constant equals that constant: cash gives the upper
bound, and no simple strategy can gain on a constant price path.

Source: derived here from [Perkowski and Prömel, *Pathwise stochastic integrals for model
free finance* (§§2.1 and 2.4, electronic reprint pp. 5 and 10)][perkowski2016pathwise]. -/
lemma superhedgingExpectation_const (b : ℝ≥0) :
    superhedgingExpectation (fun _ : PricePath T d => (b : ℝ≥0∞)) = b := by
  refine le_antisymm (superhedgingExpectation_le_const _ b fun _ => le_rfl) ?_
  unfold superhedgingExpectation
  apply le_sInf
  rintro p ⟨capital, rfl, _, H, _, hH⟩
  have h := hH (ContinuousMap.const _ 0)
  simpa only [SimpleStrategy.gain_const_path, add_zero, ENNReal.ofReal_coe_nnreal,
    liminf_const] using h

/-- The outer price of the whole space is one.

Source: derived here from [Perkowski and Prömel, *Pathwise stochastic integrals for model
free finance* (Definition 2.1, electronic reprint p. 5)][perkowski2016pathwise]. -/
@[simp]
lemma outerPrice_univ : outerPrice (Set.univ : Set (PricePath T d)) = 1 := by
  simpa [outerPrice] using superhedgingExpectation_const (T := T) (d := d) 1

/-- The gain processes of simple strategies are closed under addition if the
pointwise sum of two such gains is realized by another simple strategy.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(proof of Lemma 2.3, sum of strategies, electronic reprint p. 6)][perkowski2016pathwise]. -/
def GainsClosedUnderAddition (T : ℝ≥0) (d : ℕ) : Prop :=
  ∀ H K : SimpleStrategy T d, ∃ J : SimpleStrategy T d,
    ∀ t ω, J.gain t ω = H.gain t ω + K.gain t ω

private lemma exists_gain_sum (hadd : GainsClosedUnderAddition T d)
    (H : ℕ → SimpleStrategy T d) (n : ℕ) : ∃ J : SimpleStrategy T d,
      ∀ t ω, J.gain t ω = ∑ i ∈ Finset.range n, (H i).gain t ω := by
  induction n with
  | zero => exact ⟨SimpleStrategy.zero T d, by simp⟩
  | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨J, hJ⟩ := hadd K (H n)
      exact ⟨J, fun t ω => by rw [hJ, hK, Finset.sum_range_succ]⟩

private lemma superhedges_iUnion (hadd : GainsClosedUnderAddition T d)
    (A : ℕ → Set (PricePath T d)) (a : ℕ → ℝ≥0) (b : ℝ≥0)
    (hBudget : ∀ n, ∑ i ∈ Finset.range n, a i ≤ b)
    (hHedge : ∀ i, Superhedges (a i) ((A i).indicator fun _ => 1)) :
    Superhedges b ((⋃ i, A i).indicator fun _ => 1) := by
  classical
  choose H hA hH using hHedge
  choose G hG using fun n => exists_gain_sum hadd (fun i => H i n) n
  have budget (n : ℕ) : (∑ i ∈ Finset.range n, (a i : ℝ)) ≤ (b : ℝ) := by
    exact_mod_cast hBudget n
  refine ⟨G, ?_, ?_⟩
  · intro n ω t
    have hsum : (∑ i ∈ Finset.range n, -(a i : ℝ)) ≤
        ∑ i ∈ Finset.range n, (H i n).gain t ω :=
      Finset.sum_le_sum fun i _ => hA i n ω t
    rw [Finset.sum_neg_distrib] at hsum
    exact (neg_le_neg (budget n)).trans (by rwa [hG n])
  · intro ω
    by_cases hω : ω ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
      rw [Set.indicator_of_mem hω]
      have hdom : (fun n => ENNReal.ofReal ((a i : ℝ) + (H i n).gain (finish T) ω)) ≤ᶠ[atTop]
          (fun n => ENNReal.ofReal ((b : ℝ) + (G n).gain (finish T) ω)) := by
        filter_upwards [eventually_ge_atTop (i + 1)] with n hn
        apply ENNReal.ofReal_le_ofReal
        rw [hG n]
        calc
          (a i : ℝ) + (H i n).gain (finish T) ω ≤
              ∑ j ∈ Finset.range n, ((a j : ℝ) + (H j n).gain (finish T) ω) := by
            exact Finset.single_le_sum
              (f := fun j => (a j : ℝ) + (H j n).gain (finish T) ω)
              (fun j _ => by linarith [hA j n ω (finish T)]) (Finset.mem_range.mpr hn)
          _ = (∑ j ∈ Finset.range n, (a j : ℝ)) +
              ∑ j ∈ Finset.range n, (H j n).gain (finish T) ω := Finset.sum_add_distrib
          _ ≤ _ := add_le_add (budget n) le_rfl
      have hiH := hH i ω
      rw [Set.indicator_of_mem hi] at hiH
      exact hiH.trans (liminf_le_liminf hdom)
    · rw [Set.indicator_of_notMem hω]
      exact zero_le

/-- Once the addition law for simple-strategy gains is available, the outer price
is countably subadditive. The proof adds finitely many hedges at a time while
reserving a summable positive capital allowance, then takes the pathwise limit inferior.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(Lemma 2.3, electronic reprint p. 6)][perkowski2016pathwise]. -/
lemma outerPrice_iUnion_le_of_add (hadd : GainsClosedUnderAddition T d)
    (A : ℕ → Set (PricePath T d)) : outerPrice (⋃ i, A i) ≤ ∑' i, outerPrice (A i) := by
  classical
  let total : ℝ≥0∞ := ∑' i, outerPrice (A i)
  change outerPrice (⋃ i, A i) ≤ total
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε ht
  let w (i : ℕ) : ℝ≥0 := ε * ((2 : ℝ≥0)⁻¹ ^ (i + 1))
  have hw (i : ℕ) : 0 < w i := by dsimp [w]; positivity
  have hsumw : ∑' i, (w i : ℝ≥0∞) = (ε : ℝ≥0∞) := by
    simp_rw [w, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp), mul_one]
  have hex (i : ℕ) : ∃ a : ℝ≥0, (a : ℝ≥0∞) ≤ outerPrice (A i) + w i ∧
      Superhedges a ((A i).indicator fun _ => 1) := by
    have ht' : outerPrice (A i) < ∞ := (le_tsum (fun j => outerPrice (A j)) i).trans_lt ht
    have hlt := ENNReal.lt_add_right ht'.ne (show (w i : ℝ≥0∞) ≠ 0 by exact_mod_cast (hw i).ne')
    unfold outerPrice superhedgingExpectation at hlt
    obtain ⟨_, ⟨a, rfl, _, hH⟩, ha⟩ := sInf_lt_iff.mp hlt
    exact ⟨a, ha.le, hH⟩
  choose a ha hA using hex
  let b : ℝ≥0 := (total + ε).toNNReal
  have hb : (b : ℝ≥0∞) = total + ε :=
    ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨ht.ne, ENNReal.coe_ne_top⟩)
  have hBudget (n : ℕ) : ∑ i ∈ Finset.range n, a i ≤ b := by
    have hle : (∑ i ∈ Finset.range n, (a i : ℝ≥0∞)) ≤ b := by
      calc
        _ ≤ ∑' i, (a i : ℝ≥0∞) := sum_le_tsum _
        _ ≤ ∑' i, (outerPrice (A i) + w i) := tsum_le_tsum ha
        _ = (b : ℝ≥0∞) := by rw [hb, tsum_add, hsumw]
    exact_mod_cast hle
  have hpos : 0 < b := by
    have : (0 : ℝ≥0∞) < b := by rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast hε) le_add_self
    exact_mod_cast this
  rw [← hb]
  exact sInf_le ⟨b, rfl, hpos, superhedges_iUnion hadd A a b hBudget hA⟩

/-- The pathwise outer price gives a Mathlib outer measure once closure of simple
strategies under addition of gains is supplied.

Source: [Perkowski and Prömel, *Pathwise stochastic integrals for model free finance*
(Lemma 2.3, electronic reprint p. 6)][perkowski2016pathwise]. -/
noncomputable def outerMeasureOfGainAddition (hadd : GainsClosedUnderAddition T d) :
    OuterMeasure (PricePath T d) :=
  ⟨outerPrice, outerPrice_empty, fun h => outerPrice_mono h,
    fun A _ => outerPrice_iUnion_le_of_add hadd A⟩

end PathwiseSuperhedging
