/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Erasing approval differences with fixed-width ballots -/

@[expose] public section
namespace MathlibExt.GameTheory.FixedWidthApprovalEqualization
open Finset

/-- **Approvals delivered to a candidate by an additional list of ballots.** Each
new voter submits a set of distinct names. A named candidate receives one point
when present, regardless of the other approvals on that ballot. Repeated ballots
are allowed but approving the same candidate twice on one ballot is not.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns aggregation
of individual preferences. The additional fixed-width ballots are specified here. -/
def extra {A : Type*} [DecidableEq A] (i : A) : List (Finset A) → ℕ
  | [] => 0
  | S::L => (if i ∈ S then 1 else 0) + extra i L

/-- **One divisibility test and two endpoint bounds decide if incoming voters can equalize scores.**
For a finite nonempty candidate set, each new voter must approve exactly $b$ names,
where $b$ is a nonnegative integer and $n$ is the number of candidates. Original scores are
nonnegative integers, with named lowest and highest scorers. Fix a proposed number
$t$ of additional voters, possibly zero. Equalization is possible exactly when $n$
divides the original total plus $bt$, and that total after addition lies between $n$
times the highest original score and $n$ times the lowest original score plus $nt$.
The result builds whole ballots of the prescribed width: there is no fractional
allocation or assumption that a voter can omit unused approvals. Equalization means
every candidate finishes with the same score, not selection under a tie-break rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, refers to voting
on profiles. The arithmetic and combinatorial equalization test is derived here. -/
theorem electorate {A : Type*} [Fintype A] [DecidableEq A] (b : ℕ) (score : A → ℕ) (l h : A)
    (ends : ∀ i, score l ≤ score i ∧ score i ≤ score h) :
    let n := Fintype.card A; let old := ∑ i, score i
    ∀ t : ℕ, (∃ L : List (Finset A), L.length=t ∧ (∀ S ∈ L, S.card=b) ∧
      ∃ z : ℕ,∀ i, score i + extra i L=z) ↔ n ∣ old + t * b ∧
        n * score h≤old + t * b ∧ old + t * b≤n * (score l + t) := by
  classical
  intro n old
  have np : 0<n := Fintype.card_pos_iff.mpr ⟨h⟩
  have marks (S : Finset A) : (∑ i : A, if i ∈ S then 1 else 0)=S.card := by simp
  have used (L : List (Finset A)) (full : ∀ S ∈ L, S.card=b) : ∑ i, extra i L=L.length * b := by
    induction L with
    | nil => simp [extra]
    | cons S L ih =>
      have rest := ih (fun T mem => full T (List.mem_cons_of_mem _ mem))
      simp only [extra, sum_add_distrib, marks, rest, List.length_cons,
        full S (List.mem_cons_self ..)]
      ring
  have bound (i : A) (L : List (Finset A)) : extra i L≤L.length := by
    induction L with
    | nil => exact le_rfl
    | cons S L ih => dsimp [extra]; split_ifs <;> omega
  have realize t (d : A → ℕ) (lim : ∀ i, d i≤t) (sum : ∑ i, d i=t * b) :
      ∃ L : List (Finset A), L.length=t ∧ (∀ S ∈ L, S.card=b) ∧ ∀ i, extra i L=d i := by
    induction t generalizing d with
    | zero => exact ⟨[], rfl, by simp, fun i => (Nat.eq_zero_of_le_zero (lim i)).symm⟩
    | succ t ih =>
      let U := univ.filter (fun i => d i=t + 1); let V := univ.filter (fun i => 0<d i)
      have uv : U ⊆ V := by
        intro i hi; have v := (mem_filter.mp hi).2; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      have count (S : Finset A) : (∑ i : A, (if i ∈ S then t + 1 else 0))=S.card * (t + 1) := by
        calc _ = ∑ i : A, (if i ∈ S then 1 else 0) * (t + 1) := by
                    apply sum_congr rfl; intro i _; split_ifs <;> simp
             _ = _ := by rw [← sum_mul, marks]
      have us : U.card≤b := by
        have z : (∑ i : A, if i ∈ U then t + 1 else 0)≤∑ i, d i := by
          apply sum_le_sum; intro i _; split_ifs with h
          · exact (mem_filter.mp h).2.ge
          · exact Nat.zero_le _
        rw [sum, count, Nat.mul_comm] at z; exact Nat.le_of_mul_le_mul_left z (by omega)
      have vs : b≤V.card := by
        have z : (∑ i, d i)≤∑ i : A, if i ∈ V then t + 1 else 0 := by
          apply sum_le_sum; intro i _; by_cases e : 0<d i
          · simp [V, e, lim i]
          · simp [V, show d i=0 by omega]
        rw [sum, count, Nat.mul_comm V.card] at z; exact Nat.le_of_mul_le_mul_left z (by omega)
      obtain ⟨S, inc, sub, width⟩ := exists_subsuperset_card_eq uv us vs
      let e := fun i => d i - (if i ∈ S then 1 else 0)
      have row i : (if i ∈ S then 1 else 0) + e i=d i := by
        dsimp [e]; split_ifs with mem
        · have v := (mem_filter.mp (sub mem)).2; omega
        · omega
      have down i : e i≤t := by
        have v := row i; have upper := lim i; split_ifs at v with mem
        · omega
        · have bad : d i≠t + 1 := fun eq => mem (inc (mem_filter.mpr ⟨mem_univ _, eq⟩)); omega
      have mass := sum_congr (s₁ := univ) rfl (fun i _ => row i)
      rw [sum_add_distrib, marks, width, sum, Nat.succ_mul] at mass
      obtain ⟨L, len, full, ok⟩ := ih e down (by omega)
      refine ⟨S::L, by simp [len], ?_, fun i => by dsimp [extra]; rw [ok, row]⟩
      intro T h; rcases List.mem_cons.mp h with rfl|l; exacts [width, full T l]
  intro t; constructor
  · rintro ⟨L, len, full, z, same⟩; have all := sum_congr (s₁ := univ) rfl (fun i _ => same i)
    rw [sum_add_distrib, used L full, len, sum_const, card_univ, nsmul_eq_mul] at all
    change old + t * b=n * z at all; rw [all]
    refine ⟨dvd_mul_right .., Nat.mul_le_mul_left _ ?_, Nat.mul_le_mul_left _ ?_⟩
    · have v := same h; omega
    · have v := same l; have w := bound l L; omega
  · rintro ⟨⟨z, eq⟩, lo, hi⟩; rw [eq] at lo hi
    have low := Nat.le_of_mul_le_mul_left lo np; have high := Nat.le_of_mul_le_mul_left hi np
    let d := fun i => z - score i
    have fill i : score i + d i=z := by dsimp [d]; have h := (ends i).2.trans low; omega
    have le i : d i≤t := by dsimp [d]; have u := (ends i).1; omega
    have sum := sum_congr (s₁ := univ) rfl (fun i _ => fill i)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at sum; change old + _=n * z at sum
    obtain ⟨L, len, full, ok⟩ := realize t d le (by omega)
    exact ⟨L, len, full, z, fun i => by rw [ok, fill]⟩

end MathlibExt.GameTheory.FixedWidthApprovalEqualization
