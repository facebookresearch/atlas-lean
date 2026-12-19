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
# Cross-target random sampling revenue extraction

A fair coin per bidder gives a partition. Compute the optimal single-price *revenue* on
each side and extract that amount as a common target on the opposite side. This differs
from offering the opposite side's optimal *price*. Both extractions are executed, including
when the two target revenues agree. All expectations here hold the bid profile fixed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definitions 15.6.2, 15.6.5 and 15.6.7, pp. 280–282, and Theorem 15.6.9, pp. 282–283. The finite subset implementation, tie and boundary calculations and sharpness witness are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CrossTarget

open Finset Function DigitalGoods

variable {I : Type*}

/-- **Revenue target computed on one side.**
For a finite set of bidders take the best revenue of one posted price on their reports alone,
with the option of selling nothing. A report meeting the price exactly is counted. An empty
side has target zero. Buyers on the opposite side face this as a target, not a unit price.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.6), p. 280 and Definition 15.6.7, p. 282. The restriction to labelled finite subsets and its payment consequences are proved here. -/
noncomputable def target (S : Finset I) (b : I → ℝ) : ℝ := optimalPriceRevenue (fun i : S => b i)

private lemma target_nonneg (S : Finset I) (b : I → ℝ) : 0 ≤ target S b := zero_le_benchmark _ _

private lemma buyers (S : Finset I) (b : I → ℝ) (p : ℝ) :
    winners (fun i : S => b i) p = (S.filter (fun i => p ≤ b i)).card := by
  classical
  simp only [winners, univ_eq_attach]; rw [filter_attach (fun i => p ≤ b i), card_map, card_attach]

private lemma target_ge (S : Finset I) (b : I → ℝ) (p : ℝ) :
    p * ((S.filter fun i => p ≤ b i).card : ℝ) ≤ target S b := by
  rw [← buyers]; by_cases h : 1 ≤ winners (fun i : S => b i) p
  · exact priceRevenue_le_benchmark _ h
  · have eq : winners (fun i : S => b i) p = 0 := by omega
    rw [eq]; simpa using target_nonneg S b

private lemma side_congr (S : Finset I) {b c : I → ℝ} (eq : ∀ i ∈ S, b i = c i) :
    target S b = target S c := congrArg optimalPriceRevenue (funext (fun i : S => eq i i.property))

variable [DecidableEq I]

/-- **Customers of one side's equal-share extraction.**
At nonnegative target $T$, take the union of all subgroups of the given side whose members
can each pay $T$ divided by that subgroup's size. Empty groups contribute no customers. The
union is itself affordable: joining a larger group never raises any member's share.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.5, p. 281 (largest affordable group). The finite-union implementation inside each partition and its exact receipts are proved here. -/
noncomputable def customers (S : Finset I) (b : I → ℝ) (T : ℝ) : Finset I :=
  (S.powerset.filter (fun U => ∀ i ∈ U, T / U.card ≤ b i)).biUnion id

private lemma incl {S U : Finset I} {b : I → ℝ} {T : ℝ} (hs : U ⊆ S)
    (pay : ∀ i ∈ U, T / U.card ≤ b i) : U ⊆ customers S b T :=
  subset_biUnion_of_mem id (mem_filter.mpr ⟨mem_powerset.mpr hs, pay⟩)

private lemma clears {S : Finset I} {b : I → ℝ} {T : ℝ} (ht : 0 ≤ T) :
    customers S b T ⊆ S ∧ ∀ i ∈ customers S b T, T / (customers S b T).card ≤ b i := by
  constructor <;> intro i hi <;> obtain ⟨U, hu, m⟩ := mem_biUnion.mp hi <;>
    obtain ⟨sub, pay⟩ := mem_filter.mp hu
  · exact mem_powerset.mp sub m
  · have pos : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i, m⟩)
    have card : (U.card : ℝ) ≤ (customers S b T).card := by
      exact_mod_cast card_le_card (incl (mem_powerset.mp sub) pay)
    exact (div_le_div_of_nonneg_left ht pos card).trans (pay i m)

private lemma extraction (S : Finset I) (b : I → ℝ) (T : ℝ) (ht : 0 ≤ T) :
    (∑ i ∈ S, if i ∈ customers S b T then T / (customers S b T).card else 0) =
      (if T ≤ target S b then T else 0) := by
  let W := customers S b T
  have ok := clears (S := S) (b := b) ht
  change (∑ i ∈ S, if i ∈ W then T / W.card else 0) = _
  rw [sum_ite_mem, inter_eq_right.mpr ok.1, sum_const, nsmul_eq_mul]
  by_cases pos : 0 < T
  · have iff : W.Nonempty ↔ T ≤ target S b := by
      constructor
      · intro h; let p := T / W.card; have pp : 0 ≤ p := div_nonneg ht (Nat.cast_nonneg _)
        have sub : W ⊆ S.filter (fun i => p ≤ b i) :=
          fun i hi => mem_filter.mpr ⟨ok.1 hi, ok.2 i hi⟩
        calc T = p * W.card := (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h.card_pos.ne')).symm
             _ ≤ _ := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) pp).trans
               (target_ge S b p)
      · intro le; obtain hz | ⟨p, hp, eq⟩ := (isGreatest_benchmark 1 (fun i : S => b i)).1
        · change target S b = 0 at hz; linarith
        · let U := S.filter (fun i => p ≤ b i)
          change target S b = p * _ at eq
          rw [buyers] at eq hp; change 1 ≤ U.card at hp
          have unit : T / U.card ≤ p := (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr (le.trans_eq eq)
          apply (card_pos.mp hp).mono (incl (filter_subset ..) ?_)
          exact fun _ hi => unit.trans (mem_filter.mp hi).2
    by_cases sale : W.Nonempty
    · rw [ite_eq_left (iff.mp sale), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr sale.card_pos.ne')]
    · rw [ite_eq_right (fun h => sale (iff.mpr h)), not_nonempty_iff_eq_empty.mp sale]; simp
  · have zero : T = 0 := by linarith
    simp [zero]

/-- **Certificates for both a sample's target and its extraction.**
The target computed from a finite side is the greatest revenue of any common posted price,
including the outside option zero. At a separately fixed nonnegative target the customer set
is the greatest affordable subgroup by inclusion and charges its members equal shares. It
therefore collects the specified target if attainable and zero otherwise. If the target is
zero and all bids are nonnegative, every member of the side receives a free copy.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.6), p. 280 and Definition 15.6.5 and Lemma 15.6.6, p. 281. The per-side optimal-price and coalition certificates, including free allocations at zero, are proved here. -/
theorem side_certificate (S : Finset I) (b : I → ℝ) (T : ℝ) (ht : 0 ≤ T) :
    IsGreatest (insert 0 (Set.range (RandomSampling.sampleRevenue S b))) (target S b) ∧
    IsGreatest {U : Finset I | U ⊆ S ∧ ∀ i ∈ U, T / U.card ≤ b i} (customers S b T) ∧
    (∑ i ∈ S, if i ∈ customers S b T then T / (customers S b T).card else 0) =
      (if T ≤ target S b then T else 0) ∧
    (T = 0 → (∀ i ∈ S, 0 ≤ b i) → customers S b T = S) := by
  refine ⟨⟨?_, ?_⟩, ⟨clears ht, fun U h => incl h.1 h.2⟩, extraction _ _ _ ht, ?_⟩
  · obtain h | ⟨p, _, eq⟩ := (isGreatest_benchmark 1 (fun i : S => b i)).1
    · exact Or.inl h
    · right; refine ⟨p, ?_⟩; change target S b = p * winners _ p at eq
      rw [buyers] at eq; exact eq.symm
  · rintro _ (rfl | ⟨p, rfl⟩)
    · exact target_nonneg S b
    · exact target_ge S b p
  · rintro rfl pos; exact Subset.antisymm (clears ht).1 (incl Subset.rfl (by simpa using pos))

variable [Fintype I]

/-- **Deterministic auction for one fair partition outcome.**
On the bidder's own side, clear the equal-share extraction at the opposite side's maximum
single-price revenue. Successful bidders receive one unit and pay that side's target divided
by its number of customers. Losers pay zero. An allocated free unit at target zero is distinct
from rejection. The partition is fixed independently of all reports.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definitions 15.6.5 and 15.6.7, pp. 281–282. The per-bidder allocations and transfers in the finite mechanism and their guarantees are proved here. -/
noncomputable def auction (S : Finset I) : QuasilinearMechanism I (digitalGoodsAllocations I) where
  alloc b i := let U := if i ∈ S then S else Sᶜ; if i ∈ customers U b (target Uᶜ b) then 1 else 0
  pay b i := let U := if i ∈ S then S else Sᶜ; let T := target Uᶜ b
             if i ∈ customers U b T then T / (customers U b T).card else 0
  alloc_mem b _ i := by dsimp only; split_ifs <;> simp

private lemma transfer_sum (S : Finset I) (b : I → ℝ) :
    (∑ i, (auction S).pay b i) = (if target Sᶜ b ≤ target S b then target Sᶜ b else 0) +
      (if target S b ≤ target Sᶜ b then target S b else 0) := by
  rw [← sum_add_sum_compl S]; congr 1
  · rw [← extraction S b _ (target_nonneg Sᶜ b)]; apply sum_congr rfl
    intro i hi; simp [auction, hi]
  · rw [← extraction Sᶜ b _ (target_nonneg S b)]; apply sum_congr rfl
    intro i hi; simp [auction, mem_compl.mp hi]

omit [Fintype I] in
private lemma faced (S : Finset I) (b : I → ℝ) {i : I} (hi : i ∈ S) {T : ℝ} (ht : 0 ≤ T) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ x : ℝ, let W := customers S (update b i x) T
      (i ∈ W ↔ p ≤ x) ∧ (p ≤ x → T / W.card = p) := by
  let K := customers S (update b i T) T
  have ik : i ∈ K := by
    apply incl (U := {i}) (singleton_subset_iff.mpr hi) _ (mem_singleton_self i)
    intro j hj; obtain rfl := mem_singleton.mp hj; simp
  have top := clears (S := S) (b := update b i T) ht
  refine ⟨T / K.card, div_nonneg ht (Nat.cast_nonneg _), ?_⟩
  intro x W; have orig := clears (S := S) (b := update b i x) ht
  have sub : W ⊆ K := by
    apply incl orig.1; intro j hj; by_cases eq : j = i
    · subst j; rw [update_self]; exact div_le_self ht (by exact_mod_cast card_pos.mpr ⟨i, hj⟩)
    · simpa only [update_of_ne eq] using orig.2 j hj
  have accept (h : T / K.card ≤ x) : W = K := by
    apply Subset.antisymm sub; apply incl top.1; intro j hj; by_cases eq : j = i
    · subst j; rwa [update_self]
    · simpa only [update_of_ne eq] using top.2 j hj
  refine ⟨⟨fun m => ?_, fun h => accept h ▸ ik⟩, fun h => by rw [accept h]⟩
  have lower := div_le_div_of_nonneg_left ht (Nat.cast_pos.mpr (card_pos.mpr ⟨i, m⟩))
    (Nat.cast_le.mpr (card_le_card sub))
  exact lower.trans (by simpa only [update_self] using orig.2 i m)

/-- **The fair cross-target randomized mechanism.**
Each bidder independently joins the first side with probability one half. Use the resulting
subset's deterministic allocation and payment map, with finite nonnegative reports. Randomly
drawing the subset does not draw or change the bidders' fixed values.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.7, p. 282. The finite distribution on direct mechanisms and its realized, universal and expected guarantees are proved here. -/
noncomputable def rsre : RandomizedMechanism (fun _ : I => NNReal) ((I → ℝ) × (I → ℝ)) :=
  RandomSampling.uniformRealization.map (fun S : Finset I => (auction S).toDirect)

/-- **Universal truthfulness of the cross-target allocation and payments.**
At each fixed partition, a bidder faces a nonnegative price depending only on the other
reports. A replacement report at least that price buys one copy at precisely that price;
otherwise the bidder receives and pays zero. Thus every realization is dominant-strategy
truthful and individually rational, and the uniform random mechanism is universally truthful.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.7 and Theorem 15.6.9, p. 282 (partition and truthfulness); Exercise 15.8, p. 286 (individual offer). The actual allocation/payment identity, including free and tied bids, and universal guarantee are proved here. -/
theorem cross_incentives :
    (∀ (S : Finset I) (b : I → ℝ) i, ∃ p : ℝ, 0 ≤ p ∧ ∀ x : ℝ,
      (auction S).alloc (update b i x) i = (if p ≤ x then 1 else 0) ∧
      (auction S).pay (update b i x) i = (if p ≤ x then p else 0)) ∧
    (∀ S : Finset I, (auction S).IsDSIC ∧ (auction S).IsIndividuallyRational) ∧
    RandomizedMechanism.IsUniversallyTruthful (rsre (I := I)) quasilinearUtility := by
  have price (S : Finset I) (b : I → ℝ) (i : I) : ∃ p : ℝ, 0 ≤ p ∧ ∀ x : ℝ,
      (auction S).alloc (update b i x) i = (if p ≤ x then 1 else 0) ∧
      (auction S).pay (update b i x) i = (if p ≤ x then p else 0) := by
    let U := if i ∈ S then S else Sᶜ
    have hi : i ∈ U := by by_cases h : i ∈ S <;> simp [U, h]
    have diff (x : ℝ) : target Uᶜ (update b i x) = target Uᶜ b :=
      side_congr _ fun j hj =>
        update_of_ne (show j ≠ i from fun e => mem_compl.mp hj (e.symm ▸ hi)) _ _
    obtain ⟨p, hp, eq⟩ := faced U b hi (target_nonneg Uᶜ b)
    refine ⟨p, hp, fun x => ?_⟩; let W := customers U (update b i x) (target Uᶜ b)
    change (if i ∈ customers U _ (target Uᶜ (update b i x)) then 1 else 0) = _ ∧
      (if i ∈ customers U _ (target Uᶜ (update b i x)) then _ else 0) = _
    rw [diff]; obtain ⟨wins, unit⟩ := eq x
    by_cases h : p ≤ x
    · simp only [ite_eq_left (wins.mpr h), ite_eq_left h, true_and]; exact unit h
    · simp only [ite_eq_right (fun m => h (wins.mp m)), ite_eq_right h, and_self]
  have util (S : Finset I) (b : I → ℝ) (i : I) : ∃ p : ℝ, 0 ≤ p ∧ ∀ v x : ℝ,
      (auction S).utility i v (update b i x) = (if p ≤ x then v - p else 0) := by
    obtain ⟨p, hp, h⟩ := price S b i; refine ⟨p, hp, fun v x => ?_⟩
    rw [QuasilinearMechanism.utility, (h x).1, (h x).2]; split_ifs <;> ring
  have incentive (S : Finset I) : (auction S).IsDSIC ∧ (auction S).IsIndividuallyRational := by
    constructor
    · intro i v x b _ _ _; obtain ⟨p, _, h⟩ := util S b i; rw [h, h]; split_ifs <;> linarith
    · intro i v b _ _; obtain ⟨p, _, h⟩ := util S b i; rw [h]; split_ifs <;> linarith
  refine ⟨price, incentive, ?_⟩; intro f hf
  rw [rsre, PMF.support_map] at hf; obtain ⟨S, _, rfl⟩ := hf
  exact (QuasilinearMechanism.isDSIC_iff_isDominantStrategyIncentiveCompatible _).mp (incentive S).1

/-- **Realized cross-target receipts, including equality.**
Let the two optimal sample revenues be $A,B$. The two sides' total payments on this split
are $B$ when $B\le A$ and $A$ when $A\le B$, summed across the two tests. Thus a strict
inequality yields the smaller target, while equality yields twice the common target.
An empty side contributes no positive payment.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.7 and proof of Theorem 15.6.9, p. 282 (two extractions and the minimum lower bound). The exact piecewise receipts and tie case are proved here. -/
theorem realized (S : Finset I) (b : I → ℝ) : let A := target S b; let B := target Sᶜ b
    (∑ i, (auction S).pay b i) = (if A = B then 2 * A else min A B) ∧
      min A B ≤ ∑ i, (auction S).pay b i := by
  intro A B; rw [transfer_sum]; change (if B ≤ A then B else 0) + (if A ≤ B then A else 0) = _ ∧ _
  have : 0 ≤ A := target_nonneg _ _; rcases lt_trichotomy A B with h | h | h <;> grind

/-- **Average of the actual payments over independent fair splits.**
For fixed finite reports, average the sum of payments across every labelled subset and its
complement, giving each of the $2^n$ subsets equal probability. The randomness is over
which side each bidder joins, not its value or bid.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.7 and Theorem 15.6.9, pp. 282–283 (fair split and expected revenue). The finite-sum expression and the sharp comparison with the two-buyer benchmark are proved here. -/
noncomputable def expected (b : I → ℝ) : ℝ :=
  (∑ S : Finset I, ∑ i, (auction S).pay b i) / (2 : ℝ) ^ Fintype.card I

private lemma separate (i j : I) (ij : i ≠ j) :
    (∑ S : Finset I, if i ∈ S ∧ j ∉ S then (1 : ℝ) else 0) = 2 ^ (Fintype.card I - 2) := by
  classical
  rw [sum_boole]; let R := (univ.erase i).erase j
  have eq : (univ.filter (fun S : Finset I => i ∈ S ∧ j ∉ S)).card = R.powerset.card := by
    refine card_bij' (fun S _ => S.erase i) (fun S _ => insert i S) ?_ ?_ ?_ ?_
    · intro S hs; obtain ⟨ii, jj⟩ := (mem_filter.mp hs).2
      apply mem_powerset.mpr; intro a ha; have h := mem_erase.mp ha
      simp [R, h.1, show a ≠ j from fun e => jj (e ▸ h.2)]
    · intro S hs; have sub := mem_powerset.mp hs
      have nj : j ∉ S := fun m => (mem_erase.mp (sub m)).1 rfl
      simp [ij.symm, nj]
    · intro S hs; exact insert_erase (mem_filter.mp hs).2.1
    · intro S hs; have sub := mem_powerset.mp hs
      apply erase_insert; intro m; exact notMem_erase i univ (mem_of_mem_erase (sub m))
  have rc : R.card = Fintype.card I - 2 := by
    dsimp only [R]
    rw [card_erase_of_mem (by simp [ij.symm]), card_erase_of_mem (mem_univ i), card_univ]; omega
  rw [eq, card_powerset, rc]; push_cast; rfl

private noncomputable abbrev leftCount (W S : Finset I) := (W.filter (· ∈ S)).card
private noncomputable abbrev rightCount (W S : Finset I) := (W.filter (· ∉ S)).card

omit [Fintype I] in
private lemma mixed_pairs (W S : Finset I) : (leftCount W S : ℝ) * (rightCount W S : ℝ) =
    ∑ i ∈ W, ∑ j ∈ W.erase i, if i ∈ S ∧ j ∉ S then (1 : ℝ) else 0 := by
  have inner (i) (hi : i ∈ W) : (∑ j ∈ W.erase i, if i ∈ S ∧ j ∉ S then (1 : ℝ) else 0) =
      (if i ∈ S then (1 : ℝ) else 0) * rightCount W S := by
    let g := fun j => if i ∈ S ∧ j ∉ S then (1 : ℝ) else 0
    have z : g i = 0 := by simp [g]
    have eq : (∑ j ∈ W.erase i, g j) = ∑ j ∈ W, g j := by simpa [z] using sum_erase_add W g hi
    rw [show (∑ j ∈ W.erase i, if i ∈ S ∧ j ∉ S then (1 : ℝ) else 0) = _ from eq]
    by_cases m : i ∈ S
    · simp only [g, m, true_and, ite_true, one_mul]; exact sum_boole _ _
    · simp [g, m]
  rw [← sum_boole (fun i => i ∈ S) W, sum_mul]; exact sum_congr rfl fun i hi => (inner i hi).symm

private lemma pair_sum (W : Finset I) : (∑ S : Finset I, (leftCount W S : ℝ) * rightCount W S) =
    W.card * ((W.card : ℝ) - 1) * 2 ^ (Fintype.card I - 2) := by
  simp_rw [mixed_pairs]; rw [sum_comm]; let D := (2 : ℝ) ^ (Fintype.card I - 2)
  have block (i) (hi : i ∈ W) : (∑ S : Finset I, ∑ j ∈ W.erase i,
      if i ∈ S ∧ j ∉ S then (1 : ℝ) else 0) = ((W.card : ℝ) - 1) * D := by
    rw [sum_comm]; calc
      _ = ∑ _j ∈ W.erase i, D := sum_congr rfl fun j hj => separate i j (ne_of_mem_erase hj).symm
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi,
                         Nat.cast_sub (card_pos.mpr ⟨i, hi⟩)]; norm_num
  calc _ = ∑ _i ∈ W, (((W.card : ℝ) - 1) * D) := sum_congr rfl block
       _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private lemma smaller (W : Finset I) (hw : 2 ≤ W.card) :
    (W.card : ℝ) * (2 : ℝ) ^ Fintype.card I ≤
      4 * ∑ S : Finset I, ((min (leftCount W S) (rightCount W S) : ℕ) : ℝ) := by
  have term (S : Finset I) : (leftCount W S : ℝ) * rightCount W S ≤
      ((W.card : ℝ) - 1) * (min (leftCount W S) (rightCount W S) : ℕ) := by
    have size : leftCount W S + rightCount W S = W.card := card_filter_add_card_filter_not _
    by_cases a : leftCount W S = 0
    · simp [a]
    by_cases b : rightCount W S = 0
    · simp [b]
    rcases le_total (leftCount W S) (rightCount W S) with h | h
    · rw [min_eq_left h, mul_comm]; apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have : rightCount W S + 1 ≤ W.card := by omega
      linarith [show (rightCount W S : ℝ) + 1 ≤ W.card by exact_mod_cast this]
    · rw [min_eq_right h]; apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have : leftCount W S + 1 ≤ W.card := by omega
      linarith [show (leftCount W S : ℝ) + 1 ≤ W.card by exact_mod_cast this]
  have comp := sum_le_sum (s := (univ : Finset (Finset I))) (fun S _ => term S)
  rw [pair_sum, ← mul_sum] at comp
  have n : 2 ≤ Fintype.card I := hw.trans W.card_le_univ
  have pow : (2 : ℝ) ^ Fintype.card I = (2 : ℝ) ^ (Fintype.card I - 2) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel n, pow_add]; norm_num
  have hk : (1 : ℝ) < W.card := by exact_mod_cast (show 1 < W.card by omega)
  rw [pow]; apply le_of_mul_le_mul_left (a := (W.card : ℝ) - 1) _ (sub_pos.mpr hk)
  nlinarith only [comp]

/-- **Fourfold guarantee for random sampling revenue extraction on finite bid profiles.**
For every finite labelled profile of nonnegative bids, the expected sum of actual payments
from both cross-target extractors is at least one quarter of the greatest single-price
revenue obtainable while selling to at least two buyers (with outside value zero). This is
an expectation over independent fair bidder assignments; some realized splits earn zero.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.7 and Theorem 15.6.9 with Claim 15.6.10, pp. 282–283. The factor-four guarantee is from the theorem. Its connection to the finite transfers using counts of separated ordered buyer pairs is proved here. The zero outside option also permits signed reports in the algebraic inequality. -/
theorem fourfold (b : I → ℝ) : F2 b ≤ 4 * expected b := by
  have den : 0 < (2 : ℝ) ^ Fintype.card I := by positivity
  have nn (S : Finset I) : 0 ≤ ∑ i, (auction S).pay b i :=
    (le_min (target_nonneg S b) (target_nonneg Sᶜ b)).trans (realized S b).2
  obtain zero | ⟨p, k, eq⟩ := (isGreatest_benchmark 2 b).1
  · change F2 b = 0 at zero; rw [zero]; apply mul_nonneg (by norm_num)
    exact div_nonneg (sum_nonneg (fun S _ => nn S)) den.le
  · let W := univ.filter (fun i => p ≤ b i)
    change 2 ≤ W.card at k; change F2 b = p * W.card at eq
    by_cases pp : 0 ≤ p
    · have bound (S : Finset I) : p * (min (leftCount W S) (rightCount W S) : ℕ) ≤
          ∑ i, (auction S).pay b i := by
        have a : W.filter (· ∈ S) = S.filter (fun i => p ≤ b i) := by ext i; simp [W, and_comm]
        have c : W.filter (· ∉ S) = Sᶜ.filter (fun i => p ≤ b i) := by ext i; simp [W, and_comm]
        apply le_trans _ (realized S b).2; apply le_min
        · apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left ..)) pp).trans
          simpa only [leftCount, a] using target_ge S b p
        · apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right ..)) pp).trans
          simpa only [rightCount, c] using target_ge Sᶜ b p
      have sumBound := sum_le_sum (s := (univ : Finset (Finset I))) (fun S _ => bound S)
      rw [← mul_sum] at sumBound
      have mean := mul_le_mul_of_nonneg_left (smaller W k) pp
      rw [eq, expected, ← mul_div_assoc, le_div_iff₀ den]; nlinarith only [mean, sumBound]
    · have nonneg := zero_le_benchmark 2 b
      have pos : 0 < (W.card : ℝ) := Nat.cast_pos.mpr (by omega)
      exact False.elim ((mul_neg_of_neg_of_pos (lt_of_not_ge pp) pos).not_ge (eq ▸ nonneg))

omit [Fintype I] [DecidableEq I] in
private lemma target_empty (b : I → ℝ) : target ∅ b = 0 := by
  apply benchmark_eq_zero_of_card_lt; simp

omit [Fintype I] [DecidableEq I] in
private lemma target_single (b : I → ℝ) (i : I) (hb : 0 ≤ b i) : target {i} b = b i := by
  classical
  have paid : ({i} : Finset I).filter (fun a => b i ≤ b a) = {i} := by
    ext a; by_cases e : a = i <;> simp [e]
  apply benchmark_eq_of hb
  · rintro ⟨j, m⟩ _; have eq := mem_singleton.mp m; subst j; rw [priceRevenue, buyers]; simp [paid]
  · right; refine ⟨⟨i, mem_singleton_self _⟩, ?_, ?_⟩ <;> simp [priceRevenue, buyers, paid]

/-- **Sharp bound at two distinct bids and double collection on a positive tie.**
For two labelled bidders with nonnegative bids $x,y$, the expected receipts are half the
smaller bid if they differ, but the entire common bid if they agree. In particular bids
one and two give expected receipts $1/2$ and two-buyer benchmark $2$. No smaller factor
works on all profiles. Both bidders buy when separated with equal positive targets.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.7 and Theorem 15.6.9, p. 282 (auction and lower bound). The exact two-bid formula, including equal positive targets, and the attained sharpness example are proved here. -/
theorem two_bids (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expected ![x, y] = (if x = y then x else min x y / 2) ∧
      expected ![(1 : ℝ), 2] = 1 / 2 ∧ F2 ![(1 : ℝ), 2] = 2 := by
  have formula (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      expected ![a, b] = (if a = b then a else min a b / 2) := by
    let bids : Fin 2 → ℝ := ![a, b]
    have un : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have c0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have c1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    have cc : ({0, 1} : Finset (Fin 2)) = univ := by decide
    have u : 0 ≤ target univ bids := target_nonneg ..
    have t0 : target {0} bids = a := target_single _ _ ha
    have t1 : target {1} bids = b := target_single _ _ hb
    change expected bids = _; unfold expected
    rw [un, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]; simp only [transfer_sum, compl_empty, c0, c1, cc,
        compl_univ, target_empty, t0, t1, Fintype.card_fin, ite_eq_left u]
    rcases lt_trichotomy a b with h | h | h <;> split_ifs <;> grind
  refine ⟨formula x y hx hy, ?_, ?_⟩
  · rw [formula 1 2 (by norm_num) (by norm_num)]; norm_num
  · rw [F2_fin_two (by norm_num) (by norm_num)]; norm_num

/-- **The optimal uniform factor for cross-target revenue extraction is four.**
A real constant $c$ satisfies the two-buyer benchmark bound by $c$ times expected total
payments for every finite nonnegative bid vector exactly when $4\le c$. This statement is
about the cross-target mechanism, not the optimal-price sampling rule or a guarantee on a
single realization.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Theorem 15.6.9, pp. 282–283 (factor-four guarantee). The exact characterization of all valid factors by an attained finite-profile example is proved here. -/
theorem optimal_factor (c : ℝ) :
    (∀ (n : ℕ) (b : Fin n → ℝ), (∀ i, 0 ≤ b i) → F2 b ≤ c * expected b) ↔ 4 ≤ c := by
  constructor
  · intro h; have bad := h 2 ![1, 2] (by intro i; fin_cases i <;> norm_num)
    obtain ⟨_, E, F⟩ := two_bids 1 2 (by norm_num) (by norm_num); rw [E, F] at bad; linarith
  · intro h n b _; have le := fourfold b; have pos := zero_le_benchmark 2 b
    change 0 ≤ F2 b at pos
    exact le.trans (mul_le_mul_of_nonneg_right h (by linarith))

/-- **Expectations over the same fair partition law.**
For fixed bids the expected receipts equal the sum of realized payments weighted by the
uniform partition probabilities. For each bidder, averaging its actual utility over this
same distribution preserves the comparison between truthful reporting and any replacement
nonnegative bid. No valuation sampling is involved in either average.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 15.6.7 and Theorem 15.6.9, p. 282. The finite expected-utility comparison and agreement with the uniform partition probability mass function are proved here. -/
theorem uniform_averages (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    expected b =
      ∑ S : Finset I, (RandomSampling.uniformRealization S).toReal * ∑ i, (auction S).pay b i ∧
    ∀ i (v x : ℝ), 0 ≤ v → 0 ≤ x →
      (∑ S : Finset I, (RandomSampling.uniformRealization S).toReal *
        (auction S).utility i v (update b i x)) ≤
        ∑ S : Finset I, (RandomSampling.uniformRealization S).toReal *
          (auction S).utility i v (update b i v) := by
  constructor
  · simp only [RandomSampling.uniformRealization, PMF.ofFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_sum, expected, div_eq_inv_mul]
  · intro i v x hv hx; apply sum_le_sum; intro S _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact ((cross_incentives (I := I)).2.1 S).1 i v x b hv hx hb

/-- **Truthfulness in expectation for the lottery over direct allocation/payment maps.**
The expected quasilinear utilities exist for a truthful nonnegative report and for every
unilateral nonnegative misreport. In the probability distribution on mechanisms induced by
the fair bidder split, truthful utility is at least as large in expectation. Only finitely
many deterministic allocation/payment maps can be sampled, even with a real report space.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Theorem 15.6.9 and its truthfulness argument, p. 282. Existence and comparison of expected utilities for the finite distribution on direct mechanisms are proved here. -/
theorem truthful_in_expectation :
    RandomizedMechanism.IsTruthfulInExpectation (rsre (I := I)) quasilinearUtility := by
  classical
  let M := rsre (I := I)
  let D := univ.image (fun S : Finset I => (auction S).toDirect)
  have zero (f) (h : f ∉ D) : M f = 0 := by
    apply (PMF.apply_eq_zero_iff ..).mpr; intro mem
    rw [show M = rsre from rfl, rsre, PMF.support_map] at mem
    obtain ⟨S, _, rfl⟩ := mem; exact h (mem_image.mpr ⟨S, mem_univ _, rfl⟩)
  intro i θ x
  let val := fun (b : I → NNReal) f => (M f).toReal * quasilinearUtility i (θ i) (f b)
  have has (b : I → NNReal) :
      M.HasExpectedUtility quasilinearUtility i (θ i) b (∑ f ∈ D, val b f) :=
    hasSum_sum_of_ne_finset_zero (fun f hf => by simp [zero f hf])
  refine ⟨_, _, has _, has _, ?_⟩; apply sum_le_sum; intro f hf
  obtain ⟨S, _, rfl⟩ := mem_image.mp hf
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact (QuasilinearMechanism.isDSIC_iff_isDominantStrategyIncentiveCompatible _).mp
    ((cross_incentives (I := I)).2.1 S).1 i θ x

omit [Fintype I] in
private lemma two_tiers (S H : Finset I) (p : ℝ) :
    RandomSampling.sampleRevenue S (fun i => if i ∈ H then 100 else 1) p =
      if p ≤ 1 then p * S.card else if p ≤ 100 then p * (S ∩ H).card else 0 := by
  unfold RandomSampling.sampleRevenue; split_ifs with le hi
  · have eq : S.filter (fun i => p ≤ if i ∈ H then (100 : ℝ) else 1) = S := by
      apply filter_eq_self.mpr; intro i _; split_ifs <;> linarith
    rw [eq]
  · have eq : S.filter (fun i => p ≤ if i ∈ H then (100 : ℝ) else 1) = S ∩ H := by
      ext i; by_cases h : i ∈ H <;> simp [h, hi, le]
    rw [eq]
  · have eq : S.filter (fun i => p ≤ if i ∈ H then (100 : ℝ) else 1) = ∅ := by
      ext i; by_cases h : i ∈ H <;> simp [h, hi, le]
    rw [eq]; simp

/-- **The deterministic leave-one-out comparison earns eleven rather than 1,100.**
In a market of 1,012 bidders, eleven bid 100 and all others bid one. The full market's
unique optimal common price is 100. Removing any high bidder makes one the unique best
price; removing a low bidder leaves 100 as the unique best price. Offering each bidder the
optimizing *price* computed without that bidder collects eleven; the two-buyer benchmark
is 1,100. This is a deterministic comparison, not the cross-target auction.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 15.6.4, p. 281 (counts, values, leave-one-out prices and total eleven versus 1,100). The labelled realization and uniqueness against all real posted prices together with the benchmark are proved here. -/
theorem deterministic_example : let H := Iio (11 : Fin 1012)
    let b := fun i : Fin 1012 => if i ∈ H then (100 : ℝ) else 1
    let offer := fun i : Fin 1012 => if i ∈ H then (1 : ℝ) else 100
    (∀ p : ℝ, RandomSampling.sampleRevenue univ b p ≤ 1100 ∧
      (RandomSampling.sampleRevenue univ b p = 1100 ↔ p = 100)) ∧
    (∀ i (p : ℝ), let S := univ.erase i
      RandomSampling.sampleRevenue S b p ≤ RandomSampling.sampleRevenue S b (offer i) ∧
      (RandomSampling.sampleRevenue S b p = RandomSampling.sampleRevenue S b (offer i) ↔
        p = offer i)) ∧
    (∑ i, if offer i ≤ b i then offer i else 0) = 11 ∧ F2 b = 1100 := by
  intro H b offer
  have high : H.card = 11 := Fin.card_Iio _
  have count (p : ℝ) : RandomSampling.sampleRevenue univ b p =
      if p ≤ 1 then p * 1012 else if p ≤ 100 then p * 11 else 0 := by
    rw [two_tiers]; simp [high, Fintype.card_fin]
  have glob (p : ℝ) : RandomSampling.sampleRevenue univ b p ≤ 1100 ∧
      (RandomSampling.sampleRevenue univ b p = 1100 ↔ p = 100) := by rw [count]; split_ifs <;> grind
  refine ⟨glob, ?_, ?_, ?_⟩
  · intro i p S
    have sc : S.card = 1011 := by simp [S, Fintype.card_fin]
    have si : S ∩ H = H.erase i := by simp [S, erase_inter]
    by_cases h : i ∈ H
    · have m : (S ∩ H).card = 10 := by rw [si, card_erase_of_mem h, high]
      have o : offer i = 1 := ite_eq_left h
      rw [o, two_tiers, two_tiers, sc, m]; norm_num; split_ifs <;> grind
    · have m : (S ∩ H).card = 11 := by rw [si, erase_eq_of_notMem h, high]
      have o : offer i = 100 := ite_eq_right h
      rw [o, two_tiers, two_tiers, sc, m]; norm_num; split_ifs <;> grind
  · have eq (i) : (if offer i ≤ b i then offer i else 0) = if i ∈ H then (1 : ℝ) else 0 := by
      by_cases h : i ∈ H <;> norm_num [offer, b, h]
    simp_rw [eq, sum_boole]; simp [high]
  · have rev (p : ℝ) : priceRevenue b p = RandomSampling.sampleRevenue univ b p := rfl
    have hi : univ.filter (fun i => 100 ≤ b i) = H := by
      ext i; by_cases h : i ∈ H <;> norm_num [b, h]
    have above : 2 ≤ winners b 100 := by unfold winners; rw [hi, high]; decide
    have le := priceRevenue_le_benchmark b above
    have eq := (isGreatest_benchmark 2 b).1
    have ub : F2 b ≤ 1100 := by
      rcases eq with z | ⟨p, _, h⟩
      · change F2 b = 0 at z; rw [z]; norm_num
      · exact h.le.trans (glob p).1
    apply le_antisymm ub; rw [rev, (glob 100).2.mpr rfl] at le; exact le

end MathlibExt.GameTheory.MechanismDesign.CrossTarget
