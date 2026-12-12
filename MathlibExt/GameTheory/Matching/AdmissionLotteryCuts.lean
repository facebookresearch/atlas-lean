/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Limiting changes of priority lottery around an admissions district -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AdmissionLotteryCuts
open Finset

/-- **Boundaries between independent lottery pools.** Programs occupy the vertices of
an $n$-cycle. A Boolean label selects one of two independent lottery orders. Programs
with the same label reuse that order. At the right boundary of position $i<n$ compare
its label with position $i+1$; for a closed labeling the last reading equals the first.
Suppose duplicated seats come only from adjacent programs and each duplicated seat is
counted on one edge. Take as input each edge's expected excess duplicates under common
rather than independent priorities. No independence of duplicate events is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.5, p. 291, concerns assigning
limited places to applicants. The two-pool cyclic priority design is defined here. -/
def cuts (n : ℕ) (c : ℕ → Bool) := (range n).filter fun i => c i ≠ c (i + 1)

/-- **Optimal use of a strictly binding priority-boundary budget.** Assume $K+2≤n$ and
strictly positive premiums on the cycle. With cap $K$, put
$b=2\lfloor\min(n,K)/2\rfloor$. Exactly the even edge sets of size at most $K$ can
separate the lottery orders. Suppose a set $T$ consists of $b$ highest-premium edges,
with a positive cutoff $u$ weakly separating selected from unselected premiums. Relative
to one shared order, the largest attainable reduction in expected duplicates is the sum
on $T$. An eligible labeling attains it precisely when it uses $b$ changes, cuts every
edge strictly above $u$ and leaves every edge strictly below $u$ uncut. Increasing
the cap by two permits a strictly better labeling. The unrestricted odd-cycle optimum
and the within-pool winner law are not asserted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.5, p. 291, describes limited
places. The cyclic realizability, budget constraint and lottery comparison are derived here. -/
theorem design (n K : ℕ) (w : ℕ → ℝ) (T : Finset ℕ) (u : ℝ) (pos : 0 < u)
    (binding : K + 2 ≤ n) (premiums : ∀ i < n, 0 < w i)
    (subset : T ⊆ range n) (size : T.card = 2 * (min n K / 2))
    (above : ∀ i ∈ T, u ≤ w i) (below : ∀ i ∈ range n, i ∉ T → w i ≤ u) :
    let valid := fun k c => c n=c 0 ∧ (cuts n c).card ≤ k
    let best := ∑ i ∈ T, w i
    (∀ S : Finset ℕ, (∃ c, valid K c ∧ cuts n c=S) ↔ S ⊆ range n ∧ S.card ≤ K ∧ S.card % 2=0) ∧
      IsGreatest {z | ∃ c, valid K c ∧ (∑ i ∈ cuts n c, w i)=z} best ∧
      (∀ c, valid K c → ((∑ i ∈ cuts n c, w i)=best ↔ (cuts n c).card=T.card ∧
        (∀ i ∈ range n, u < w i → i ∈ cuts n c) ∧ ∀ i ∈ cuts n c, u ≤ w i)) ∧
      ∃ c, valid (K + 2) c ∧ best < ∑ i ∈ cuts n c, w i := by
  classical
  intro valid best
  have parity c t : (cuts t c).card % 2=(if c t=c 0 then 0 else 1) := by
    induction t with
    | zero => simp [cuts]
    | succ t ih =>
      have nt : t ∉ cuts t c := fun h => Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp h).1)
      have step : cuts (t + 1) c=if c t=c (t + 1) then cuts t c else insert t (cuts t c) := by
        dsimp [cuts]; rw [Finset.range_add_one, filter_insert]; split_ifs <;> grind
      rw [step]; cases a : c 0 <;> cases b : c t <;> cases e : c (t + 1) <;>
        simp_all <;> omega
  have realize (k : ℕ) (S : Finset ℕ) :
      (∃ c, valid k c ∧ cuts n c=S) ↔ S ⊆ range n ∧ S.card ≤ k ∧ S.card % 2=0 := by
    constructor
    · rintro ⟨c,⟨eq, budget⟩, rfl⟩; exact ⟨filter_subset .., budget, by simp [parity, eq]⟩
    · rintro ⟨sub, cap, even⟩; let p := fun j => (S ∩ range j).card % 2
      let c := fun j => decide (p j=1); have p0 : p 0=0 := by simp [p]
      have pn : p n=0 := by dsimp [p]; rw [inter_eq_left.mpr sub]; exact even
      have eq : cuts n c=S := by
        ext i; simp only [cuts, mem_filter, mem_range]; by_cases h : i ∈ S
        · have early := mem_range.mp (sub h); refine ⟨fun _ => h, fun _ => ⟨early, ?_⟩⟩
          have step : S ∩ range (i + 1)=insert i (S ∩ range i) := by
            ext j; simp [Finset.range_add_one]; grind
          have na : i ∉ S ∩ range i := by simp
          have cstep : p (i + 1)=((S ∩ range i).card + 1) % 2 := by
            dsimp [p]; rw [step, card_insert_of_notMem na]
          dsimp only [c]; simp only [ne_eq, decide_eq_decide, cstep]; dsimp [p]; omega
        · have step : S ∩ range (i + 1)=S ∩ range i := by
            ext j; simp [Finset.range_add_one]; grind
          simp [h, c, p, step]
      exact ⟨c,⟨by simp [c, pn, p0], eq ▸ cap⟩, eq⟩
  obtain ⟨c0, good, ach⟩ := (realize K T).2 ⟨subset, by omega, by omega⟩
  have result c (v : valid K c) : (∑ i ∈ cuts n c, w i) ≤ best ∧
      ((∑ i ∈ cuts n c, w i)=best ↔ (cuts n c).card=T.card ∧
        (∀ i ∈ range n, u < w i → i ∈ cuts n c) ∧ ∀ i ∈ cuts n c, u ≤ w i) := by
    let S := cuts n c; obtain ⟨sub, cap, ev⟩ := (realize K S).1 ⟨c, v, rfl⟩
    have card : S.card ≤ T.card := by have a := card_le_card sub; rw [card_range] at a; omega
    let slack := fun i => max 0 (w i - u)
    have one s : (∑ i ∈ s, w i)=(s.card : ℝ) * u+∑ i ∈ s, (w i - u) := by
      rw [sum_sub_distrib]; simp
    have top : best=(T.card : ℝ) * u+∑ i ∈ range n, slack i := by
      rw [show best=∑ i ∈ T, w i from rfl, one]; congr 1; calc
        _ = ∑ i ∈ T, slack i := by
          apply sum_congr rfl; intro i hi; exact (max_eq_right (sub_nonneg.mpr (above i hi))).symm
        _ = _ := sum_subset subset (fun i hi miss => max_eq_left (sub_nonpos.mpr (below i hi miss)))
    let loss := fun i => max 0 (u - w i)
    have ident i : w i - u=slack i - loss i := by dsimp [slack, loss]; grind
    have rest : (∑ i ∈ range n, slack i)=(∑ i ∈ S, slack i)+∑ i ∈ range n \ S, slack i := by
      rw [← sum_sdiff sub]; ring
    have gap : best - (∑ i ∈ S, w i)=((T.card : ℝ) - S.card) * u+
        (∑ i ∈ range n \ S, slack i)+∑ i ∈ S, loss i := by
      rw [top, one S]; simp_rw [ident]; rw [sum_sub_distrib, rest]; ring
    have n1 : 0 ≤ (T.card : ℝ) - S.card := sub_nonneg.mpr (by exact_mod_cast card)
    have n2 := sum_nonneg (s := range n \ S) (fun i _ => le_max_left 0 (w i - u))
    have n3 := sum_nonneg (s := S) (fun i _ => le_max_left 0 (u - w i))
    change 0 ≤ ∑ i ∈ range n \ S, slack i at n2; change 0 ≤ ∑ i ∈ S, loss i at n3
    refine ⟨by linarith only [gap, n2, n3, mul_nonneg n1 pos.le],⟨?_, ?_⟩⟩
    · intro eq; change (∑ i ∈ S, w i)=best at eq
      have a : ((T.card : ℝ) - S.card) * u=0 := by
        linarith only [gap, eq, n2, n3, mul_nonneg n1 pos.le]
      have nd := (mul_eq_zero.mp a).resolve_right pos.ne'
      have sc : S.card=T.card := by exact_mod_cast (sub_eq_zero.mp nd).symm
      have b : (∑ i ∈ range n \ S, slack i)=0 := by linarith only [gap, eq, n2, n3, a]
      have e : (∑ i ∈ S, loss i)=0 := by linarith only [gap, eq, n2, n3, a]
      have high := (sum_eq_zero_iff_of_nonneg
          (fun i (_ : i ∈ range n \ S) => le_max_left 0 (w i - u))).1 b
      have low := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ S) => le_max_left 0 (u - w i))).1 e
      refine ⟨sc, ?_, ?_⟩
      · intro i hi wi; by_contra no; have v := high i (mem_sdiff.mpr ⟨hi, no⟩); grind
      · intro i hi; have v := low i hi; grind
    · rintro ⟨sc, high, low⟩; change S.card=T.card at sc
      have b : ∑ i ∈ range n \ S, slack i=0 := by
        apply sum_eq_zero; intro i hi; obtain ⟨r, notin⟩ := mem_sdiff.mp hi
        exact max_eq_left (sub_nonpos.mpr (le_of_not_gt (fun h => notin (high _ r h))))
      have e : ∑ i ∈ S, loss i=0 :=
        sum_eq_zero (fun i hi => max_eq_left (sub_nonpos.mpr (low i hi)))
      rw [sc, b, e] at gap; linarith only [gap]
  refine ⟨realize K,⟨⟨c0, good, by rw [ach]⟩, ?_⟩, fun c v => (result c v).2, ?_⟩
  · rintro _ ⟨c, v, rfl⟩; exact (result _ v).1
  · have rem : 1 < ((range n) \ T).card := by rw [card_sdiff_of_subset subset, card_range]; omega
    obtain ⟨i, j, im, jm, ne⟩ := one_lt_card_iff.mp rem
    obtain ⟨ir, it⟩ := mem_sdiff.mp im; obtain ⟨jr, jt⟩ := mem_sdiff.mp jm
    let U := insert i (insert j T); have fresh : i ∉ insert j T := by simp [ne, it]
    have cardU : U.card=T.card + 2 := by
      dsimp [U]; rw [card_insert_of_notMem fresh, card_insert_of_notMem jt]
    have subU : U ⊆ range n := insert_subset ir (insert_subset jr subset)
    obtain ⟨c, v, hc⟩ := (realize (K + 2) U).2 ⟨subU, by omega, by omega⟩
    refine ⟨c, v, ?_⟩; rw [hc]; dsimp [best, U]; rw [sum_insert fresh, sum_insert jt]
    linarith only [premiums i (mem_range.mp ir), premiums j (mem_range.mp jr)]

end MathlibExt.GameTheory.AdmissionLotteryCuts
