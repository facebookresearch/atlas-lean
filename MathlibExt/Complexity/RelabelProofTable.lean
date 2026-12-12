/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# A one-query proof table for graph non-isomorphism

A table gives one bit for each possible labelled adjacency matrix. The verifier needs no
isomorphism algorithm: it hides its choice of input by relabelling that input, then checks
one table entry. In the isomorphic case, corresponding permutations require opposite bits
at the same address. A bounded fair-bit implementation handles unused permutation codes
explicitly rather than assuming that a uniform permutation is an integral number of fair bits.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, Example 18.3(1), p. 354, <https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace ComplexityTheory.RelabelProof

open Finset Equiv

local notation "Gph" n:arg => (Fin n → Fin n → Bool)

/-- **One adjacency-table query on a relabelled input.**
For two labelled $n$-vertex graphs, a bit $b$ selects an input and a permutation shuffles both
indices of its adjacency matrix. The verifier reads the proof bit at that matrix and accepts
if it equals $b$. Permutations may be applied to arbitrary Boolean matrices, so the same test
works for directed graphs and for undirected simple graphs.

Source: Arora and Barak, 8 January 2007 draft, Example 18.3(1), p. 354,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the source's ideal
one-query verifier, with the inverse labelling convention absorbed into the permutation. -/
@[expose] def checkBit {n : ℕ} (g h : Gph n) (table : Gph n → Bool)
    (b : Bool) (p : Perm (Fin n)) : Bool :=
  table (fun i j ↦ (if b then h else g) (p i) (p j)) == b

private def rename {n : ℕ} (g : Gph n) (p : Perm (Fin n)) : Gph n := fun i j ↦ g (p i) (p j)

/-- **Perfect completeness and exact one-half soundness for a uniform relabelling.**
If no vertex permutation carries $g$ to $h$, one fixed proof table answers correctly for every
hidden bit and every permutation. If a permutation does carry $g$ to $h$, every table wins on
exactly $n!$ of the $2n!$ pairs of hidden bit and permutation. This includes graphs with
nontrivial automorphisms: addresses need not all have distinct labels.

Source: Arora and Barak, 8 January 2007 draft, Example 18.3(1), p. 354,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives completeness one and
acceptance at most one half. Here equality for every table follows by pairing permutations. -/
theorem ideal_gap {n : ℕ} (g h : Gph n) :
    let iso := ∃ p : Perm (Fin n), ∀ i j, h i j = g (p i) (p j)
    (¬iso → ∃ table, ∀ b p, checkBit g h table b p = true) ∧
    (iso → ∀ table, (∑ p : Perm (Fin n), ∑ b : Bool,
      (if checkBit g h table b p then 1 else 0 : ℕ)) = n.factorial) := by
  classical
  constructor
  · intro hn
    let table (a : Gph n) := decide (∃ p, a = rename h p)
    refine ⟨table, fun b p ↦ ?_⟩
    cases b
    · have hd : ¬∃ q, rename g p = rename h q := by
        rintro ⟨q,he⟩; apply hn
        refine ⟨q.symm.trans p, fun i j ↦ ?_⟩
        simpa [rename] using (congrFun (congrFun he (q.symm i)) (q.symm j)).symm
      change (decide (∃ q, rename g p = rename h q) == false) = true
      simp [hd]
    · have ht : ∃ q, rename h p = rename h q := ⟨p,rfl⟩
      change (decide (∃ q, rename h p = rename h q) == true) = true
      simp [ht]
  · rintro ⟨q,hq⟩ table
    let score (p : Perm (Fin n)) := if table (rename g p) then 1 else (0 : ℕ)
    let miss (p : Perm (Fin n)) := if table (rename g p) then 0 else (1 : ℕ)
    have hr (p : Perm (Fin n)) : rename h p = rename g (q * p) :=
      funext fun i ↦ funext fun j ↦ hq _ _
    have sum_b (p : Perm (Fin n)) : (∑ b : Bool, (if checkBit g h table b p then 1 else 0 : ℕ)) =
        score (q*p) + miss p := by
      rw [Fintype.sum_bool]; change
        (if table (rename h p) == true then 1 else 0) +
          (if table (rename g p) == false then 1 else 0) = score (q * p) + miss p
      unfold score miss; rw [hr]; cases table (rename g (q * p)) <;>
        cases table (rename g p) <;> rfl
    simp_rw [sum_b]; rw [sum_add_distrib]
    rw [show ∑ p, score (q*p) = ∑ p, score p from Equiv.sum_comp (Equiv.mulLeft q) score]
    rw [← sum_add_distrib]; have hone (p) : score p + miss p = 1 := by
      simp only [score,miss]; split <;> decide
    simp [hone, Fintype.card_perm]

private def unrank : (n : ℕ) → Fin n.factorial ≃ Perm (Fin n)
  | 0 => (show Fin 1 ≃ Perm (Fin 0) from Equiv.ofUnique _ _)
  | n+1 => (finCongr (Nat.factorial_succ n)).trans
      (finProdFinEquiv.symm.trans
        (((Equiv.refl _).prodCongr (unrank n)).trans Perm.decomposeFin.symm))

/-- **A bounded fair-bit version of the graph table query.**
Read a selector bit and a binary permutation code of width $r=1+\lfloor\log_2(n!)\rfloor$.
Codes less than $n!$ select permutations bijectively by factorial digits. Larger codes accept
without a query. This preserves perfect completeness without unbounded rejection sampling;
the one-trial soundness is not claimed to remain exactly one half.

Source: Arora and Barak, 8 January 2007 draft, Example 18.3(1), p. 354,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source samples a uniform permutation.
This fixed-budget implementation and its unused-code rule are supplied here. -/
def fairCheck {n : ℕ} (g h : Gph n) (table : Gph n → Bool) (b : Bool)
    (code : Fin (2 ^ (Nat.log 2 n.factorial + 1))) : Bool :=
  if hc : code.val < n.factorial then checkBit g h table b (unrank n ⟨code,hc⟩) else true

private theorem fair_count {n : ℕ} (g h : Gph n) (q : Perm (Fin n))
    (hq : ∀ i j, h i j = g (q i) (q j)) (table : Gph n → Bool) :
    (∑ c : Fin (2 ^ (Nat.log 2 n.factorial + 1)), ∑ b : Bool,
      (if fairCheck g h table b c then 1 else 0 : ℕ)) =
      n.factorial + (2 ^ (Nat.log 2 n.factorial + 1) - n.factorial) * 2 := by
  let N := 2 ^ (Nat.log 2 n.factorial + 1)
  have hn : n.factorial ≤ N := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  let f (i : ℕ) := if hi : i < n.factorial then ∑ b : Bool,
    (if checkBit g h table b (unrank n ⟨i,hi⟩) then 1 else 0 : ℕ) else 2
  have he (c : Fin N) : (∑ b : Bool, (if fairCheck g h table b c then 1 else 0 : ℕ)) = f c := by
    by_cases hl : c.val < n.factorial <;> simp [fairCheck, f, hl]
  simp_rw [he]; rw [Fin.sum_univ_eq_sum_range]
  change (∑ i ∈ range N, f i) = _
  conv_lhs => rw [← Nat.add_sub_of_le hn, sum_range_add]
  have sub : (∑ i ∈ range n.factorial, f i) = n.factorial := by
    rw [← Fin.sum_univ_eq_sum_range]; simp only [f, Fin.is_lt, dite_true]
    exact (Equiv.sum_comp (unrank n) (fun p ↦ ∑ b : Bool,
      (if checkBit g h table b p then 1 else 0 : ℕ))).trans ((ideal_gap g h).2 ⟨q,hq⟩ table)
  rw [sub]; simp [f, N, Nat.not_lt.mpr (Nat.le_add_right ..)]

private theorem all_count {A : Type*} [Fintype A] (p : A → Bool) (k : ℕ) :
    (univ.filter fun x : Fin k → A ↦ ∀ i, p (x i) = true).card =
      (univ.filter fun a : A ↦ p a = true).card ^ k := by
  classical
  let S := univ.filter fun a : A ↦ p a = true
  let T := univ.filter fun x : Fin k → A ↦ ∀ i, p (x i) = true
  let e : T ≃ (Fin k → S) :=
    { toFun := fun x i ↦ ⟨x.val i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.property).2 i⟩⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val, mem_filter.mpr ⟨mem_univ _,
        fun i ↦ (mem_filter.mp (f i).property).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e

/-- **Three bounded trials preserve perfect completeness and have soundness below one half.**
With $n$ vertices, put $r=1+\lfloor\log_2(n!)\rfloor$. Take three independent trials, each with
one fair selector bit and an $r$-bit integer code, using the same fixed proof table. If the
graphs are nonisomorphic, some table passes every tape. If they are isomorphic, at most
$27/64$ of tapes pass all three tests. Each tape costs $3(r+1)\le3(n^2+2)$ bits and there are
at most three table reads; unused codes accept without reading.

Source: Arora and Barak, 8 January 2007 draft, Example 18.3(1), p. 354,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses a uniform permutation
and one read with soundness at most $1/2$. These three bounded fair-bit trials avoid assuming
that $n!$ is a power of two; no oracle for generating a random permutation is required. -/
theorem three_trials {n : ℕ} (g h : Gph n) :
    let r := Nat.log 2 n.factorial + 1
    let iso := ∃ p : Perm (Fin n), ∀ i j, h i j = g (p i) (p j)
    3 * (r + 1) ≤ 3 * (n ^ 2 + 2) ∧
    (¬iso → ∃ table, ∀ (x : Fin 3 → Fin (2 ^ r) × Bool) i,
      fairCheck g h table (x i).2 (x i).1 = true) ∧
    (iso → ∀ table, 64 * (univ.filter fun x : Fin 3 → Fin (2 ^ r) × Bool ↦
      ∀ i, fairCheck g h table (x i).2 (x i).1 = true).card ≤ 27 * (2 ^ r * 2) ^ 3) := by
  intro r _
  have hfac : n.factorial ≤ 2 ^ (n ^ 2) := calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := by rw [← pow_mul, sq]
  have hl := Nat.log_mono_right (b := 2) hfac; rw [Nat.log_pow (by decide)] at hl
  refine ⟨by dsimp [r]; omega, ?_, ?_⟩
  · intro hn; obtain ⟨tbl,ht⟩ := (ideal_gap g h).1 hn
    exact ⟨tbl, fun x i ↦ by unfold fairCheck; split <;> simp [ht]⟩
  · rintro ⟨q,hq⟩ tbl
    let ok (c : Fin (2 ^ r) × Bool) := fairCheck g h tbl c.2 c.1
    change 64 * (univ.filter fun x : Fin 3 → _ ↦ ∀ i, ok (x i) = true).card ≤ _
    rw [all_count]
    have eq : (univ.filter fun c ↦ ok c = true).card = n.factorial + (2 ^ r - n.factorial) * 2 := by
      have hf := fair_count g h q hq tbl
      have hh := Fintype.sum_prod_type (fun c : Fin (2 ^ r) × Bool ↦ if ok c then 1 else (0 : ℕ))
      rw [sum_boole] at hh; exact hh.trans hf
    have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n.factorial
    have hp := Nat.pow_log_le_self 2 (Nat.factorial_ne_zero n)
    have bound : 4 * (univ.filter fun c ↦ ok c = true).card ≤ 3 * (2 ^ r * 2) := by
      rw [eq]; dsimp [r]; rw [pow_succ] at hn ⊢; omega
    have hh := Nat.pow_le_pow_left bound 3
    simpa only [mul_pow, show 4 ^ 3 = 64 by decide, show 3 ^ 3 = 27 by decide] using hh

end ComplexityTheory.RelabelProof
