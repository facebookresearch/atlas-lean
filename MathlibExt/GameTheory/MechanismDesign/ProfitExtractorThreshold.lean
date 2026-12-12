/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RandomSamplingOptimalPrice
import Mathlib.Tactic

/-!
# Two implementations of a fixed-target digital-goods extractor

All bidders can receive a copy. A present payment of zero is distinguished from not receiving
a copy. The independently fixed revenue target is nonnegative; values and submitted bids are
finite. The alternative implementation counts one bidder as willing at every candidate price,
without admitting an infinite report to the strategy space.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.6.2, Definition 15.6.5 and Lemma 15.6.6, p. 281, and Exercise 15.8, p. 286. The exercise asks for the equivalence of two implementations. The finite replacement, exact thresholds, tie conventions and boundary certificates are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.DigitalGoods.Extractor

open Finset Function

variable {I : Type*} [Fintype I]

/-- **Largest feasible group at a fixed revenue target.**
Given finite real reports $b$ and a nonnegative target $T$, take the largest positive size $k$
for which at least $k$ reports meet $T/k$. The result is zero if no positive size qualifies.
Zero is a sentinel, not an offer of a free item at an infeasible positive target.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.5, p. 281 (maximal equal-sharing group). The inclusive count and zero-sentinel formulation on finite real reports are defined here; their equivalence to individual offers is proved here. -/
noncomputable def group (T : ℝ) (b : I → ℝ) : ℕ :=
  Nat.findGreatest (fun k : ℕ => k ≤ winners b (T / k)) (Fintype.card I)

private lemma feasible (T : ℝ) (b : I → ℝ) : group T b ≤ winners b (T / group T b) :=
  Nat.findGreatest_spec (P := fun k : ℕ => k ≤ winners b (T / k)) (m := 0)
    (Nat.zero_le _) (Nat.zero_le _)

private lemma bounded {T : ℝ} {b : I → ℝ} {k : ℕ} (h : k ≤ winners b (T / k)) : k ≤ group T b :=
  Nat.le_findGreatest (h.trans (winners_le_card _ _)) h

private lemma count_eq {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) (h : 0 < group T b) :
    winners b (T / group T b) = group T b := by
  have le := feasible T b
  have hp := div_le_div_of_nonneg_left ht (Nat.cast_pos.mpr h) (Nat.cast_le.mpr le :
    (group T b : ℝ) ≤ winners b (T / group T b))
  exact le_antisymm (bounded (winners_antitone b hp)) le

/-- **Allocation and payment from the common sale size.**
At a fixed nonnegative target and finite real bids, a bidder receives one copy at the common
price $T/k$ exactly if the maximal group has positive size $k$ and its bid meets that price.
Return the payment with the allocation, or no payment and no allocation on rejection.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.5, p. 281 (common payment and failure to extract). The allocation/payment distinction at price zero is made explicit and its properties are proved here. -/
noncomputable def sale (T : ℝ) (b : I → ℝ) (i : I) : Option ℝ :=
  if 0 < group T b ∧ T / group T b ≤ b i then some (T / group T b) else none

/-- **Own-report-independent offer for a profit extractor.**
To price a bidder, replace that bidder's report by $T$, compute the maximal group size $K$,
and offer $T/K$. For a nonnegative target, this finite replacement counts the bidder at all
positive candidate sizes, exactly as an infinite placeholder would. The bidder's actual
report is not used to compute its offer.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.8, p. 286 (counterfactual infinite bid). Replacing infinity by the finite target and all properties of that replacement are proved here. -/
noncomputable def offer [DecidableEq I] (T : ℝ) (b : I → ℝ) (i : I) : ℝ :=
  T / group T (update b i T)

variable [DecidableEq I]

private lemma finite_top {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) (i : I) {k : ℕ} (hk : 0 < k) :
    winners (update b i T) (T / k) = #(univ.filter fun j => j = i ∨ T / k ≤ b j) := by
  unfold winners; congr 1; ext j; by_cases e : j = i
  · subst j; simp [div_le_self ht (by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  · simp [e]

private lemma top_pos {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) (i : I) : 0 < group T (update b i T) := by
  apply bounded (k := 1); rw [finite_top ht b i Nat.zero_lt_one]; apply card_pos.mpr
  exact ⟨i, by simp⟩

private lemma group_le_top {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) (i : I) :
    group T b ≤ group T (update b i T) := by
  by_cases e : group T b = 0
  · simp [e]
  · apply bounded; apply (feasible T b).trans; rw [finite_top ht b i (Nat.pos_of_ne_zero e)]
    apply card_le_card; intro j hj; exact mem_filter.mpr ⟨mem_univ _, Or.inr (mem_filter.mp hj).2⟩

/-- **The counterfactual group certificate and an immutable offer.**
For any bidder $i$ and nonnegative target $T$, its counterfactual group size $K$ is positive
and is the greatest positive $k$ supported by $i$ together with all other bids meeting $T/k$.
The actual sale size never exceeds $K$, even if the actual bid exceeds $T$. Replacing the
bidder's report by any real number leaves that bidder's offer unchanged.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.8, p. 286 (counterfactual size used for each offer). The exact finite certificate and all-replacement invariance are proved here. -/
theorem offer_certificate {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) (i : I) :
    let K := group T (update b i T)
    IsGreatest {k : ℕ | 0 < k ∧ k ≤ #(univ.filter fun j => j = i ∨ T / k ≤ b j)} K ∧
      group T b ≤ K ∧ ∀ x : ℝ, offer T (update b i x) i = offer T b i := by
  have pos := top_pos ht b i
  refine ⟨⟨⟨pos, ?_⟩, ?_⟩, group_le_top ht b i, fun x => by simp [offer]⟩
  · rw [← finite_top ht b i pos]; exact feasible _ _
  · rintro k ⟨hk, h⟩; rw [← finite_top ht b i hk] at h; exact bounded h

/-- **The infinite-bid posted offer implements the common allocation and payment.**
For finite reports, a nonnegative target, any bidder and any replacement bid $x$, the ordinary
extractor after the replacement awards a copy exactly when $x$ meets the offer computed from
the other reports. On acceptance it charges that offer and the sale size equals the maximal
counterfactual size. Rejection means no copy even if others trade. Equality at the offer buys.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.8, p. 286 (equivalence question, inclusive acceptance), and Definition 15.6.5, p. 281. The pointwise equality of both allocation and payment and the accepted group-size identity are proved here. -/
theorem implements_offer {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) (i : I) (x : ℝ) :
    sale T (update b i x) i = (if offer T b i ≤ x then some (offer T b i) else none) ∧
      (offer T b i ≤ x → group T (update b i x) = group T (update b i T)) := by
  let d := update b i x
  let K := group T (update b i T)
  have pos : 0 < K := top_pos ht b i
  have le : group T d ≤ K := by simpa [d] using group_le_top ht d i
  have acc (h : offer T b i ≤ x) : group T d = K := by
    apply le_antisymm le; apply bounded
    have same : winners d (T / K) = winners (update b i T) (T / K) := by
      rw [finite_top ht b i pos]; unfold winners; congr 1; ext j; by_cases e : j = i
      · subst j; simpa [d] using (show T / K ≤ x from h)
      · simp [d, e]
    rw [same]; exact feasible _ _
  refine ⟨?_, acc⟩; change sale T d i = _
  have self : d i = x := update_self ..
  by_cases h : offer T b i ≤ x
  · rw [ite_eq_left h]; unfold sale; rw [acc h, self, ite_eq_left ⟨pos, h⟩]; rfl
  · rw [ite_eq_right h]; apply ite_eq_right; rintro ⟨hg, hp⟩; apply h
    change T / K ≤ x; rw [← self]; exact (div_le_div_of_nonneg_left ht (Nat.cast_pos.mpr hg)
      (Nat.cast_le.mpr le)).trans hp

/-- **Least winning bid and comparative statics of the offer.**
Fix a nonnegative target $T$, a bidder in an $n$-bidder market and all rival reports. The
least real replacement bid receiving a copy is the offered price itself, between $T/n$ and
$T$ inclusive. Increasing any collection of rivals' reports cannot raise that price; the
bidder's own reports in the two profiles may be unrelated. This also covers the free offer.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.8, p. 286 (individual counterfactual offer with inclusive acceptance). The least-winning-bid characterization, bounds and monotonicity with respect to rivals are proved here. -/
theorem critical_bid {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) (i : I) :
    IsLeast {x : ℝ | (sale T (update b i x) i).isSome} (offer T b i) ∧
      T / Fintype.card I ≤ offer T b i ∧ offer T b i ≤ T ∧
      ∀ a : I → ℝ, (∀ j, j ≠ i → b j ≤ a j) → offer T a i ≤ offer T b i := by
  have pos := top_pos ht b i
  have win (x : ℝ) : (sale T (update b i x) i).isSome ↔ offer T b i ≤ x := by
    rw [(implements_offer ht b i x).1]; split_ifs <;> simp_all
  refine ⟨⟨(win _).mpr le_rfl, fun x hx => (win x).mp hx⟩,
    div_le_div_of_nonneg_left ht (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr (Nat.findGreatest_le _)),
    div_le_self ht (by exact_mod_cast pos), ?_⟩
  intro a raises; apply div_le_div_of_nonneg_left ht (Nat.cast_pos.mpr pos); apply Nat.cast_le.mpr
  apply bounded; apply (feasible T (update b i T)).trans
  apply card_le_card; intro j hj; have le := (mem_filter.mp hj).2
  apply mem_filter.mpr; refine ⟨mem_univ _, le.trans ?_⟩
  by_cases e : j = i
  · subst j; simp
  · simpa [e] using raises j e

/-- **The fixed-target extractor as a direct quasilinear mechanism.**
For each bidder, the common sale rule returns either a unit allocation and its payment or
no allocation and zero charge. The declared feasible allocations allow every subset to buy.
The target is a revenue amount fixed before the reports, not a price charged per person.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.5, p. 281. The binary direct mechanism is defined here and its threshold and revenue guarantees are proved here. -/
noncomputable def mechanism (T : ℝ) : QuasilinearMechanism I (digitalGoodsAllocations I) where
  alloc b i := if (sale T b i).isSome then 1 else 0
  pay b i := (sale T b i).getD 0
  alloc_mem b _ i := by dsimp only; split_ifs <;> simp

/-- **Dominance, participation, and the exact utility loss from a false report.**
For a fixed nonnegative revenue target and any bidder with true value $v$, the utility under
an arbitrary bid $x$ is $v-p$ if $x$ meets the report-independent offer $p$, and is zero
otherwise. Truth maximizes utility and never gives negative utility; a zero bid pays zero.
A bid crossing the cutoff in the wrong direction loses $|v-p|$ in utility; otherwise the
loss is zero. No distribution over reports or values is assumed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Lemma 15.6.6, p. 281 (truthfulness), and Exercise 15.8, p. 286 (posted offer). The explicit utility and loss formulas, individual rationality and normalization certificates are proved here. -/
theorem incentives {T : ℝ} (ht : 0 ≤ T) : let M := mechanism (I := I) T
    M.IsDSIC ∧ M.IsIndividuallyRational ∧ M.IsNormalized ∧
    ∀ (b : I → ℝ) i (v x : ℝ), let p := offer T b i
      M.utility i v (update b i x) = (if p ≤ x then v - p else 0) ∧
      M.utility i v (update b i v) - M.utility i v (update b i x) =
        (if (p ≤ v ∧ x < p) ∨ (v < p ∧ p ≤ x) then |v - p| else 0) := by
  let M := mechanism (I := I) T
  have util (b : I → ℝ) (i : I) (v x : ℝ) : M.utility i v (update b i x) =
      (if offer T b i ≤ x then v - offer T b i else 0) := by
    unfold QuasilinearMechanism.utility; simp only [M, mechanism, (implements_offer ht b i x).1]
    split_ifs <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i v x b _ _ _; rw [util, util]; split_ifs <;> linarith
  · intro i v b _ _; rw [util]; split_ifs <;> linarith
  · intro i b _; change (sale T (update b i 0) i).getD 0 = 0
    rw [(implements_offer ht b i 0).1]; split_ifs with h
    · have hp : 0 ≤ offer T b i := div_nonneg ht (Nat.cast_nonneg _); simpa using le_antisymm h hp
    · rfl
  · intro b i v x; refine ⟨util b i v x, ?_⟩; rw [util, util]
    split_ifs <;> grind [abs_of_nonneg, abs_of_nonpos]

omit [DecidableEq I]

private lemma customers (T : ℝ) (b : I → ℝ) (i : I) :
    (sale T b i).isSome ↔ 0 < group T b ∧ T / group T b ≤ b i := by
  unfold sale; split_ifs <;> simp_all

/-- **Unique largest affordable coalition and absence of tie rationing.**
For any nonnegative target and finite real reports, the set actually served is the greatest
by inclusion among the empty set and all nonempty sets whose members can each pay an equal
share of the target. Its cardinality is the maximal feasible size. In particular there cannot
be an additional bidder at the clearing price excluded by a tie-breaking rule.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.5, p. 281 (largest group sharing the target). The inclusion characterization, uniqueness and exact cardinality certificate on finite real reports are proved here. -/
theorem coalition_certificate {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) :
    let S := univ.filter fun i => (sale T b i).isSome
    S.card = group T b ∧ IsGreatest {s : Finset I | s = ∅ ∨
      (s.Nonempty ∧ ∀ i ∈ s, T / s.card ≤ b i)} S := by
  classical
  let S := univ.filter fun i => (sale T b i).isSome
  have mem (i : I) : i ∈ S ↔ 0 < group T b ∧ T / group T b ≤ b i := by
    simp only [S, mem_filter, mem_univ, true_and, customers]
  have card : S.card = group T b := by
    by_cases pos : 0 < group T b
    · have eq : S = univ.filter (fun i => T / group T b ≤ b i) := by ext i; simp [mem i, pos]
      rw [eq]; exact count_eq ht b pos
    · have eq : S = ∅ := by ext i; simp [mem i, pos]
      rw [eq, card_empty]; omega
  refine ⟨card, ⟨?_, ?_⟩⟩
  · rcases S.eq_empty_or_nonempty with e | h
    · exact Or.inl e
    · exact Or.inr ⟨h, fun i hi => card ▸ (mem i |>.mp hi).2⟩
  · rintro s (rfl | ⟨hs, afford⟩)
    · exact empty_subset _
    · have sub : s ⊆ univ.filter (fun i => T / s.card ≤ b i) := fun i hi =>
        mem_filter.mpr ⟨mem_univ _, afford i hi⟩
      have le := bounded (show s.card ≤ winners b (T / s.card) from card_le_card sub)
      intro i hi; apply (mem i).mpr
      exact ⟨hs.card_pos.trans_le le, (div_le_div_of_nonneg_left ht (Nat.cast_pos.mpr hs.card_pos)
        (Nat.cast_le.mpr le)).trans (afford i hi)⟩

private lemma can_extract {T : ℝ} (ht : 0 < T) (b : I → ℝ) :
    0 < group T b ↔ T ≤ optimalPriceRevenue b := by
  constructor
  · intro pos; have m := count_eq ht.le b pos
    have bound := priceRevenue_le_benchmark (k := 1) b (p := T / group T b) (by omega)
    rw [priceRevenue, m, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne')] at bound; exact bound
  · intro le
    have h := (isGreatest_benchmark 1 b).1
    rcases h with e | ⟨p, hp, hrev⟩
    · change benchmark 1 b = 0 at e; change T ≤ benchmark 1 b at le; linarith
    · have npos : 0 < winners b p := hp
      have enough : T ≤ p * winners b p := le.trans_eq hrev
      have per := (div_le_iff₀ (Nat.cast_pos.mpr npos)).mpr enough
      exact npos.trans_le (bounded (winners_antitone b per))

/-- **Exact receipts, failure to clear, and a free sale at a zero target.**
For a nonnegative target $T$ the revenue of the common-price extractor is $T$ if it is at
most the optimal single-price revenue, and zero otherwise. At a positive target the group
is nonempty exactly when this revenue benchmark reaches the target. On nonnegative reports
a zero target serves everyone for free, including bidders reporting zero; in an empty market
this allocates nothing. Bids equal to a positive sale price pay and receive a copy as usual.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.5 and Lemma 15.6.6, p. 281 (zero receipts on failure and target guarantee for feasible profiles). The equivalence with the posted-price benchmark, finite-sum receipts and zero-target behavior are proved here. -/
theorem revenue_certificate {T : ℝ} (ht : 0 ≤ T) (b : I → ℝ) :
    (∑ i, (mechanism T).pay b i) = (if T ≤ optimalPriceRevenue b then T else 0) ∧
    (0 < T → (0 < group T b ↔ T ≤ optimalPriceRevenue b)) ∧
    (T = 0 → (∀ i, 0 ≤ b i) → group T b = Fintype.card I ∧ ∀ i, sale T b i = some 0) := by
  have receipts : (∑ i, (mechanism T).pay b i) = (group T b : ℝ) * (T / group T b) := by
    have single (i : I) : (mechanism T).pay b i =
        (if (sale T b i).isSome then (1 : ℝ) else 0) * (T / group T b) := by
      dsimp only [mechanism]; unfold sale; split_ifs <;> simp_all
    simp_rw [single]; rw [← sum_mul, sum_boole, (coalition_certificate ht b).1]
  refine ⟨?_, fun pos => can_extract pos b, ?_⟩
  · rw [receipts]; rcases ht.eq_or_lt with z | pos
    · subst T; simp
    · by_cases h : T ≤ optimalPriceRevenue b
      · rw [ite_eq_left h, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ((can_extract pos b).mpr h).ne')]
      · have e : group T b = 0 := by
          by_contra! g; exact h ((can_extract pos b).mp (Nat.pos_of_ne_zero g))
        simp [e, h]
  · rintro rfl hb
    have w : winners b 0 = Fintype.card I := by simp [winners, hb]
    have eq : group 0 b = Fintype.card I := by
      apply le_antisymm (Nat.findGreatest_le _); apply bounded; simp [w]
    refine ⟨eq, fun i => ?_⟩
    have hcard : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    simp [sale, eq, hcard, hb]

end MathlibExt.GameTheory.MechanismDesign.DigitalGoods.Extractor
