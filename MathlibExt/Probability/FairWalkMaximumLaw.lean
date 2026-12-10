/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SimpleRandomWalkMaximum
import MathlibExt.Probability.Distributions.BinomialEventCount
import Mathlib.Tactic

/-! # Distribution of the maximum of a fair simple walk

Sum the joint reflection law over endpoints on opposite sides of a positive level.
For level zero use endpoint symmetry. The up-step count has the binomial law.
-/

open Finset MeasureTheory
open scoped Function
namespace ProbabilityTheory.SimpleRandomWalkMaximum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma fair_steps {X : ℕ → Ω → ℤ} (hm : ∀ i, Measurable (X i))
    (hf : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2) :
    ∀ᵐ ω ∂μ, ∀ i, X i ω = 1 ∨ X i ω = -1 := by
  rw [ae_all_iff]
  intro i
  let U := {ω | X i ω = 1}
  let D := {ω | X i ω = -1}
  have hU : MeasurableSet U := (hm i) (measurableSet_singleton 1)
  have hD : MeasurableSet D := (hm i) (measurableSet_singleton (-1))
  change U ∪ D ∈ ae μ
  rw [mem_ae_iff_prob_eq_one (hU.union hD), measure_union _ hD, (hf i).1, (hf i).2]
  · exact ENNReal.add_halves 1
  · exact Set.disjoint_left.mpr fun _ (h₁ : X i _ = 1) (h₂ : X i _ = -1) ↦ by omega

private lemma signed_endpoint {X : ℕ → Ω → ℤ} (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2) (n : ℕ) (k : ℤ) :
    μ.real {ω | walkPosition X n ω = k} = if |k| ≤ n ∧ ((n:ℤ) + k) % 2 = 0 then
        (n.choose ((n + k) / 2).toNat : ℝ) / 2 ^ n else 0 := by
  classical
  let E (i : Fin n) := X i ⁻¹' {1}
  let C (ω : Ω) := {i : Fin n | ω ∈ E i}.ncard
  have hE (i) : MeasurableSet (E i) := hm _ (measurableSet_singleton _)
  have hind : iIndepSet E μ := iIndepSet_iff_meas_biInter hE |>.mpr fun F ↦
    (hi.precomp (Fin.val_injective (n := n))).measure_inter_preimage_eq_mul F
      (sets := fun _ ↦ {1}) (fun _ _ ↦ measurableSet_singleton _)
  have hp (i : Fin n) : μ.real (E i) = 1/2 := by
    change (μ {ω | X i ω = 1}).toReal = _; rw [(hf i).1]; norm_num
  have hcount (ω) : C ω ≤ n := by simpa [C] using (Set.ncard_le_card {i : Fin n | ω ∈ E i})
  have hs : ∀ᵐ ω ∂μ, walkPosition X n ω = 2 * (C ω : ℤ) - n := by
    filter_upwards [fair_steps hm hf] with ω hω
    have he (i : Fin n) : X i ω = (if ω ∈ E i then 2 else 0) - 1 := by
      rcases hω i with h|h <;> simp [E, h]
    rw [walkPosition, ← Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n]
    simp only [he, sum_sub_distrib, ← sum_filter, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, C, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    ring
  split_ifs with hk
  · let j := ((n+k)/2).toNat
    have hval : 2 * (j : ℤ) = n + k := by dsimp [j]; have := (abs_le.mp hk.1).1; omega
    have hj : j ≤ n := by have := (abs_le.mp hk.1).2; omega
    have hevt : {ω | walkPosition X n ω = k} =ᵐ[μ] {ω | C ω = j} := by
      filter_upwards [hs] with ω hω; omega
    rw [measureReal_congr hevt, hind.measureReal_ncard_eq hE hp j]
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    simp [j, div_eq_mul_inv]
  · have hevt : {ω | walkPosition X n ω = k} =ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hs] with ω hω; change walkPosition X n ω = k ↔ False
      refine iff_false_intro fun h ↦ hk ?_; rw [abs_le]; have := hcount ω; omega
    rw [measureReal_congr hevt, measureReal_empty]

private lemma measurable_maximum {X : ℕ → Ω → ℤ} (hm : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (fun ω ↦ partialSups (fun j ↦ walkPosition X j ω) k) := by
  have hs (j : ℕ) : Measurable (walkPosition X j) := Finset.measurable_sum _ fun i _ ↦ hm i
  induction k with
  | zero => simpa only [partialSups_zero] using hs 0
  | succ k ih =>
    have e (ω : Ω) := partialSups_succ (fun j ↦ walkPosition X j ω) k
    simp only [Order.succ_eq_add_one] at e
    simp_rw [e]; exact ih.max (hs (k+1))

-- Sum reflection over the endpoints strictly below a positive level.
private lemma below {X : ℕ → Ω → ℤ} (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2) (n : ℕ)
    (a : ℤ) (ha : 0 ≤ a) :
    let s := walkPosition X n
    let m := fun ω ↦ partialSups (fun j ↦ walkPosition X j ω) n
    μ {ω | a ≤ m ω ∧ s ω < a} = μ {ω | a < s ω} := by
  intro s m
  let L (j : ℕ) := {ω | a ≤ m ω ∧ s ω = a - (j:ℤ) - 1}
  let U (j : ℕ) := {ω | s ω = a + j + 1}
  have hs (k : ℕ) : Measurable (walkPosition X k) :=
    Finset.measurable_sum _ fun i _ ↦ hm i
  have hL (j) : MeasurableSet (L j) :=
    (measurableSet_le measurable_const (measurable_maximum hm n)).inter
      ((hs n) (measurableSet_singleton _))
  have hU (j) : MeasurableSet (U j) := (hs n) (measurableSet_singleton _)
  have ldis : Pairwise (Disjoint on L) := by
    intro i j hij; apply Set.disjoint_left.mpr; intro ω h₁ h₂
    have v₁ := h₁.2; have v₂ := h₂.2; omega
  have udis : Pairwise (Disjoint on U) := by
    intro i j hij; apply Set.disjoint_left.mpr; intro ω h₁ h₂
    change s ω = a + i + 1 at h₁; change s ω = a + j + 1 at h₂; omega
  have hunL : {ω | a ≤ m ω ∧ s ω < a} = ⋃ j, L j := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
    · rintro ⟨h₁,h₂⟩; exact ⟨(a - s ω - 1).toNat, h₁, by omega⟩
    · rintro ⟨j,h⟩; exact ⟨h.1, by have := h.2; omega⟩
  have hunU : {ω | a < s ω} = ⋃ j, U j := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
    · intro h; exact ⟨(s ω - a - 1).toNat, by change s ω = _; omega⟩
    · rintro ⟨j,h⟩; change s ω = _ at h; omega
  rw [hunL, hunU, measure_iUnion ldis hL, measure_iUnion udis hU]
  apply tsum_congr; intro j
  rcases ha.eq_or_lt with rfl | ha
  · have hnon (ω : Ω) : 0 ≤ m ω := by
      simpa [m, walkPosition] using
        le_partialSups_of_le (fun k ↦ walkPosition X k ω) (Nat.zero_le n)
    let c : ℤ := j + 1
    have hL' : L j = {ω | s ω = -c} := by ext ω; simp [L, c, hnon]; omega
    have hU' : U j = {ω | s ω = c} := by simp [U, c]
    rw [hL', hU', ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := μ) (s := {ω | s ω = c})]
    congr 1
    change μ.real {ω | walkPosition X n ω = -c} = μ.real {ω | walkPosition X n ω = c}
    rw [signed_endpoint hm hi hf n (-c), signed_endpoint hm hi hf n c, abs_neg]
    split_ifs with h₁ h₂ h₂
    · rw [Nat.choose_symm_of_eq_add (show n = (((n : ℤ) + -c) / 2).toNat +
          (((n : ℤ) + c) / 2).toNat by have := abs_le.mp h₁.1; omega)]
    · exfalso; apply h₂; exact ⟨h₁.1, by omega⟩
    · exfalso; apply h₁; exact ⟨h₂.1, by omega⟩
    · rfl
  · simpa only [L, U, show 2*a - (a - (j:ℤ) - 1) = a + j + 1 by omega] using
      (reflection_probability μ X hm hi hf n (a := a) (b := a - j - 1) ha (by omega)).1

private lemma walk_tail {X : ℕ → Ω → ℤ} (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2) (n : ℕ)
    (a : ℤ) (ha : 0 ≤ a) :
    let s := walkPosition X n
    let m := fun ω ↦ partialSups (fun j ↦ walkPosition X j ω) n
    μ.real {ω | a ≤ m ω} = μ.real {ω | s ω = a} + 2 * μ.real {ω | a < s ω} := by
  intro s m
  let B := {ω | a ≤ m ω ∧ s ω < a}
  let E := {ω | s ω = a}
  let U := {ω | a < s ω}
  have hs : Measurable s := Finset.measurable_sum _ fun i _ ↦ hm i
  have hmU : MeasurableSet U := measurableSet_lt measurable_const hs
  have hmE : MeasurableSet E := hs (measurableSet_singleton _)
  have hsle (ω) : s ω ≤ m ω := le_partialSups_of_le (fun k ↦ walkPosition X k ω) (le_refl n)
  have eu : Disjoint E U := Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
    change s ω = a at h₁; change a < s ω at h₂; omega
  have beu : Disjoint B (E ∪ U) := Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
    rcases h₂ with h | h
    · change s ω = a at h; have := h₁.2; omega
    · change a < s ω at h; have := h₁.2; omega
  have split : {ω | a ≤ m ω} = B ∪ (E ∪ U) := by
    ext ω; change a ≤ m ω ↔ (a ≤ m ω ∧ s ω < a) ∨ s ω = a ∨ a < s ω
    have := hsle ω; omega
  have eq : μ.real B = μ.real U := congrArg ENNReal.toReal (below hm hi hf n a ha)
  rw [split, measureReal_union beu (hmE.union hmU), measureReal_union eu hmU, eq]
  change μ.real U + (μ.real E + μ.real U) = μ.real E + 2 * μ.real U
  ring


/-- **Distribution of the maximum of a fair simple walk.** Let $S_n$ be a walk from zero with
independent increments taking each sign $\pm1$ with probability $1/2$, and put
$M_n=\max_{0\le j\le n}S_j$. For every integer $a\ge0$,
$P(M_n\ge a)=P(S_n=a)+2P(S_n>a)$ and $P(M_n=a)=P(S_n=a)+P(S_n=a+1)$.
The latter equals $P(S_n=a)$ if $n+a$ is even and $P(S_n=a+1)$ otherwise. For every integer $k$,
$P(S_n=k)=2^{-n}\binom{n}{(n+k)/2}$ if $|k|\le n$ and $n+k$ is even, and is zero otherwise.
Almost surely $0\le M_n\le n$.

Sources:
- Grinstead and Snell, *Introduction to Probability*, CHANCE Project version, 4 July 2006,
  [§12.1, Exercise 9, p. 483](https://math.dartmouth.edu/~prob/prob/prob.pdf#page=491),
  gives the parity formula, attributing it to Feller; its displayed time range omits time zero.
- Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, The Simple Random
  Walk, [The Maximum Position](https://www.randomservices.org/random/bernoulli/Walk.html#max),
  includes time zero in the maximum and states the point masses; the tail identity is
  derived here. -/
public theorem maximum_distribution (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2) (n : ℕ) :
    let s := walkPosition X n
    let m := fun ω ↦ partialSups (fun j ↦ walkPosition X j ω) n
    (∀ a : ℤ, 0 ≤ a →
      μ.real {ω | a ≤ m ω} = μ.real {ω | s ω = a} + 2 * μ.real {ω | a < s ω} ∧
      μ.real {ω | m ω = a} = μ.real {ω | s ω = a} + μ.real {ω | s ω = a + 1} ∧
      μ.real {ω | m ω = a} = if (n + a) % 2 = 0 then μ.real {ω | s ω = a}
        else μ.real {ω | s ω = a + 1}) ∧
    (∀ k : ℤ, μ.real {ω | s ω = k} = if |k| ≤ n ∧ (n + k) % 2 = 0 then
        (n.choose ((n + k) / 2).toNat : ℝ) / 2 ^ n else 0) ∧
    ∀ᵐ ω ∂μ, 0 ≤ m ω ∧ m ω ≤ n := by
  intro s m
  have hpm := signed_endpoint hm hi hf n
  have hsupport : ∀ᵐ ω ∂μ, 0 ≤ m ω ∧ m ω ≤ n := by
    filter_upwards [fair_steps hm hf] with ω hω
    refine ⟨by simpa [m, walkPosition] using
      le_partialSups_of_le (fun k ↦ walkPosition X k ω) (Nat.zero_le n), ?_⟩
    apply partialSups_le
    intro k hk
    calc walkPosition X k ω ≤ ∑ _i ∈ range k, (1 : ℤ) :=
          sum_le_sum fun i _ ↦ by rcases hω i with h | h <;> omega
      _ ≤ n := by simpa using hk
  refine ⟨fun a ha ↦ ?_, hpm, hsupport⟩
  have ht := walk_tail hm hi hf n a ha
  have hnext := walk_tail hm hi hf n (a + 1) (by omega)
  change μ.real {ω | a ≤ m ω} = μ.real {ω | s ω = a} + 2 * μ.real {ω | a < s ω} at ht
  change μ.real {ω | a+1 ≤ m ω} = μ.real {ω | s ω = a+1} + 2 * μ.real {ω | a+1 < s ω} at hnext
  have hs : Measurable s := Finset.measurable_sum _ fun i _ ↦ hm i
  have splitm : {ω | a ≤ m ω} = {ω | m ω = a} ∪ {ω | a+1 ≤ m ω} := by
    ext ω; change a ≤ m ω ↔ m ω = a ∨ a+1 ≤ m ω; omega
  have splits : {ω | a < s ω} = {ω | s ω = a+1} ∪ {ω | a+1 < s ω} := by
    ext ω; change a < s ω ↔ s ω = a+1 ∨ a+1 < s ω; omega
  have dm : Disjoint {ω | m ω = a} {ω | a+1 ≤ m ω} := Set.disjoint_left.mpr fun ω h h' ↦ by
    change m ω = _ at h; change _ ≤ m ω at h'; omega
  have ds : Disjoint {ω | s ω = a+1} {ω | a+1 < s ω} := Set.disjoint_left.mpr fun ω h h' ↦ by
    change s ω = _ at h; change _ < s ω at h'; omega
  refine ⟨ht, ?_⟩
  rw [splitm, measureReal_union dm (measurableSet_le measurable_const (measurable_maximum hm n)),
    splits, measureReal_union ds (measurableSet_lt measurable_const hs)] at ht
  have hmass : μ.real {ω | m ω = a} = μ.real {ω | s ω = a} + μ.real {ω | s ω = a + 1} := by linarith
  refine ⟨hmass, ?_⟩
  rw [hmass]
  by_cases h : ((n : ℤ) + a) % 2 = 0
  · have h' : ¬ ((n : ℤ) + (a + 1)) % 2 = 0 := by omega
    rw [ite_eq_left h, hpm (a + 1), ite_eq_right (fun hc ↦ h' hc.2), add_zero]
  · rw [ite_eq_right h, hpm a, ite_eq_right (fun hc ↦ h hc.2), zero_add]

end ProbabilityTheory.SimpleRandomWalkMaximum
