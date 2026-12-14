/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClosestString.Basic
public import CSLibExt.Computability.Complexity.DenseSAT
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dense CNF-SAT reduces to CLOSEST STRING: the instance and its correctness

For a dense CNF formula `φ` whose clauses have at most `B` slots, the instance `csInst B φ` has
strings of `4 * (B + 1)` bits, read as `2 * (B + 1)` bit pairs, and radius `2 * (B + 1)`.
The pairs come in two kinds: slot `j < B` has a *variable pair* (index `2 * j`) and a *forced pair*
(index `2 * j + 1`), and the last slot has a free pair (index `2 * B`) and a forced pair (index
`2 * B + 1`). The strings are

* the all-zero string and the all-one string, which force every center to have exactly one half
  of its bits equal to one;
* for every pair, the string with ones exactly at that pair: the center has a one in every
  pair, hence exactly one;
* for every forced pair, the string with a single one at its first bit: the center's forced pairs
  are `(1, 0)`;
* for every clause, the string with the pairs of its slots: absent slots give `(0, 0), (0, 0)`,
  the literal `x_j` gives `(1, 0), (1, 0)` and the literal `¬x_j` gives `(0, 1), (1, 0)`, and
  the last slot gives `(0, 0), (0, 1)`.

A center is then an assignment (its variable pairs are `(x_j, ¬x_j)`), and the distance from a
clause string is `2 * B + 3 - 2 * T` where `T` is the number of satisfied literals, so it is at
most the radius `2 * B + 2` exactly when the clause is satisfied.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

open Cslib.Complexity.DenseSAT

/-- The pair of a slot at one of its two pair indices.

Source: derived here. -/
def slotPair : Option Bool → ℕ → Bool × Bool
  | none, _ => (false, false)
  | some true, _ => (true, false)
  | some false, k => if k = 0 then (false, true) else (true, false)

/-- The pair of the clause string `C` at pair index `i`, for `B` slots.

Source: derived here. -/
def cfun (B : ℕ) (C : Clause) (i : ℕ) : Bool × Bool :=
  if i < 2 * B then slotPair (C.getD (i / 2) none) (i % 2)
  else if i = 2 * B then (false, false) else (false, true)

/-- The string of a clause.

Source: derived here. -/
def crow (B : ℕ) (C : Clause) : List Bool := ofFn (2 * B + 2) (cfun B C)

/-- The string with the pair `q` at index `τ` and `(0, 0)` elsewhere.

Source: derived here. -/
def prow (m τ : ℕ) (q : Bool × Bool) : List Bool :=
  ofFn m (fun i => if i = τ then q else (false, false))

/-- The strings of the instance for `B` slots and the formula `φ`.

Source: derived here. -/
def csRows (B : ℕ) (φ : CNF) : List (List Bool) :=
  [ofFn (2 * B + 2) (fun _ => (false, false)), ofFn (2 * B + 2) (fun _ => (true, true))] ++
    (List.range (2 * B + 2)).map (fun τ => prow (2 * B + 2) τ (true, true)) ++
    (List.range (B + 1)).map (fun j => prow (2 * B + 2) (2 * j + 1) (true, false)) ++
    φ.map (crow B)

/-- The CLOSEST STRING instance of a dense CNF formula.

Source: derived here. -/
def csInst (B : ℕ) (φ : CNF) : ClosestStringInstance := (csRows B φ, 2 * B + 2)

theorem ones_add_hd2_one (q : Bool × Bool) : ones q + hd2 q (true, true) = 2 := by
  rcases q with ⟨a, b⟩; cases a <;> cases b <;> simp [ones, hd2]

theorem hd2_zero (q : Bool × Bool) : hd2 q (false, false) = ones q := by
  rcases q with ⟨a, b⟩; cases a <;> cases b <;> simp [ones, hd2]

theorem ones_le_two (q : Bool × Bool) : ones q ≤ 2 := by
  rcases q with ⟨a, b⟩; cases a <;> cases b <;> simp [ones]

theorem ones_eq_one_iff (q : Bool × Bool) : ones q = 1 ↔ q = (true, false) ∨ q = (false, true) := by
  rcases q with ⟨a, b⟩; cases a <;> cases b <;> simp [ones]

/-- The distance from a string with one special pair, in terms of the number of ones.

Source: derived here. -/
theorem hd_prow (m : ℕ) (p : ℕ → Bool × Bool) (τ : ℕ) (hτ : τ < m) (q : Bool × Bool) :
    hd (ofFn m p) (prow m τ q) + ones (p τ) =
      hd2 (p τ) q + ∑ i ∈ Finset.range m, ones (p i) := by
  unfold prow
  rw [hd_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hτ),
    ← Finset.add_sum_erase _ (fun i => ones (p i)) (Finset.mem_range.mpr hτ)]
  have : ∑ i ∈ (Finset.range m).erase τ, hd2 (p i) (if i = τ then q else (false, false)) =
      ∑ i ∈ (Finset.range m).erase τ, ones (p i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have : i ≠ τ := (Finset.mem_erase.mp hi).1
    simp [this, hd2_zero]
  rw [this]
  simp only [ite_true]
  omega

/-- The number of satisfied literals at slot `j` of a clause (zero or one) under the assignment `a`:
one when slot `j` holds the literal `x_j = b` and `a j = b`.

Source: derived here. -/
def satAt (a : ℕ → Bool) (C : Clause) (j : ℕ) : ℕ :=
  match C.getD j none with
  | some b => if a j = b then 1 else 0
  | none => 0

theorem slot_cost (s : Option Bool) (q : Bool × Bool) (hq : ones q = 1) :
    hd2 q (slotPair s 0) + hd2 (true, false) (slotPair s 1) +
      2 * (match s with | some b => if q.1 = b then 1 else 0 | none => 0) = 2 := by
  rcases (ones_eq_one_iff q).mp hq with rfl | rfl <;> rcases s with _ | _ | _ <;>
    simp [hd2, slotPair]

theorem sum_range_pairs (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- The distance from a clause string, for a center whose pairs have one one each and whose forced
pairs are `(1, 0)`.

Source: derived here. -/
theorem hd_crow (B : ℕ) (p : ℕ → Bool × Bool) (C : Clause)
    (hone : ∀ i < 2 * B + 2, ones (p i) = 1) (hforced : ∀ j ≤ B, p (2 * j + 1) = (true, false)) :
    hd (ofFn (2 * B + 2) p) (crow B C) +
      2 * ∑ j ∈ Finset.range B, satAt (fun j => (p (2 * j)).1) C j = 2 * B + 3 := by
  unfold crow
  rw [hd_ofFn, show 2 * B + 2 = 2 * (B + 1) by ring, sum_range_pairs, Finset.sum_range_succ]
  have key : ∀ j ∈ Finset.range B,
      (hd2 (p (2 * j)) (cfun B C (2 * j)) + hd2 (p (2 * j + 1)) (cfun B C (2 * j + 1))) +
        2 * satAt (fun j => (p (2 * j)).1) C j = 2 := by
    intro j hj
    have hjB : j < B := Finset.mem_range.mp hj
    have h0 : cfun B C (2 * j) = slotPair (C.getD j none) 0 := by
      simp [cfun, show 2 * j < 2 * B by omega, show 2 * j / 2 = j by omega]
    have h1 : cfun B C (2 * j + 1) = slotPair (C.getD j none) 1 := by
      simp [cfun, show 2 * j + 1 < 2 * B by omega, show (2 * j + 1) / 2 = j by omega,
        show (2 * j + 1) % 2 = 1 by omega]
    rw [h0, h1, hforced j (by omega)]
    have := slot_cost (C.getD j none) (p (2 * j)) (hone _ (by omega))
    simpa [satAt] using this
  have hsum : ∑ j ∈ Finset.range B,
      (hd2 (p (2 * j)) (cfun B C (2 * j)) + hd2 (p (2 * j + 1)) (cfun B C (2 * j + 1))) +
      2 * ∑ j ∈ Finset.range B, satAt (fun j => (p (2 * j)).1) C j = 2 * B := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl key]
    simp [mul_comm]
  have hb : hd2 (p (2 * B)) (cfun B C (2 * B)) +
      hd2 (p (2 * B + 1)) (cfun B C (2 * B + 1)) = 3 := by
    have h0 : cfun B C (2 * B) = (false, false) := by simp [cfun]
    have h1 : cfun B C (2 * B + 1) = (false, true) := by simp [cfun]
    rw [h0, h1, hforced B le_rfl, hd2_zero, hone _ (by omega)]
    simp [hd2]
  omega

theorem length_crow (B : ℕ) (C : Clause) : (crow B C).length = 2 * (2 * B + 2) := length_ofFn _ _

theorem length_prow (m τ : ℕ) (q : Bool × Bool) : (prow m τ q).length = 2 * m := length_ofFn _ _

/-- Every string of the instance has `2 * (2 * B + 2)` bits.

Source: derived here. -/
theorem length_of_mem_csRows (B : ℕ) (φ : CNF) (s : List Bool) (hs : s ∈ csRows B φ) :
    s.length = 2 * (2 * B + 2) := by
  simp only [csRows, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hs
  rcases hs with ((hs | ⟨τ, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨C, _, rfl⟩
  · rcases hs with rfl | rfl <;> exact length_ofFn _ _
  · exact length_prow _ _ _
  · exact length_prow _ _ _
  · exact length_crow _ _

/-- The instance of a dense formula is well formed.

Source: derived here. -/
theorem wellFormed_csInst (B : ℕ) (φ : CNF) : WellFormed (csInst B φ) := by
  intro s hs t ht
  rw [length_of_mem_csRows B φ s hs, length_of_mem_csRows B φ t ht]

private theorem one_le_of_sum_eq {m : ℕ} (f : ℕ → ℕ) (h1 : ∀ i < m, 1 ≤ f i)
    (hs : ∑ i ∈ Finset.range m, f i = m) : ∀ i < m, f i = 1 := by
  intro i hi
  by_contra hne
  have h2 : 2 ≤ f i := by have := h1 i hi; omega
  have : ∑ i ∈ Finset.range m, 1 < ∑ i ∈ Finset.range m, f i :=
    Finset.sum_lt_sum (fun i hi' => h1 i (Finset.mem_range.mp hi'))
      ⟨i, Finset.mem_range.mpr hi, by omega⟩
  simp at this
  omega

/-- A formula whose clauses have at most `B` slots is satisfiable exactly when its CLOSEST STRING
instance is feasible.

Source: derived here. -/
theorem feasible_csInst_iff (B : ℕ) (φ : CNF) (hφ : ∀ C ∈ φ, C.length ≤ B) :
    ClosestStringFeasible (csInst B φ) ↔ ∃ a, cnfSat φ a := by
  have hZ : (csRows B φ).getD 0 [] = ofFn (2 * B + 2) (fun _ => (false, false)) := by
    simp [csRows]
  constructor
  · rintro ⟨c, hlen, hall⟩
    rw [csInst, hZ, length_ofFn] at hlen
    obtain ⟨p, rfl⟩ := exists_ofFn (2 * B + 2) c hlen
    have hd : ∀ s ∈ csRows B φ, hd (ofFn (2 * B + 2) p) s ≤ 2 * B + 2 := fun s hs => hall s hs
    set S := ∑ i ∈ Finset.range (2 * B + 2), ones (p i) with hS
    have hz := hd (ofFn (2 * B + 2) (fun _ => (false, false))) (by simp [csRows])
    have ho := hd (ofFn (2 * B + 2) (fun _ => (true, true))) (by simp [csRows])
    rw [hd_ofFn] at hz ho
    simp only [hd2_zero] at hz
    have hsum2 : S + ∑ i ∈ Finset.range (2 * B + 2), hd2 (p i) (true, true) =
        2 * (2 * B + 2) := by
      rw [hS, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => ones_add_hd2_one (p i))]
      simp [mul_comm]
    have hSeq : S = 2 * B + 2 := by omega
    have hge : ∀ τ < 2 * B + 2, 1 ≤ ones (p τ) := by
      intro τ hτ
      have he := hd (prow (2 * B + 2) τ (true, true)) (by
        simp only [csRows, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inr ⟨τ, hτ, rfl⟩)))
      have := hd_prow (2 * B + 2) p τ hτ (true, true)
      have h2 := ones_add_hd2_one (p τ)
      omega
    have hone : ∀ i < 2 * B + 2, ones (p i) = 1 :=
      one_le_of_sum_eq (fun i => ones (p i)) hge hSeq
    have hforced : ∀ j ≤ B, p (2 * j + 1) = (true, false) := by
      intro j hj
      have hτ : 2 * j + 1 < 2 * B + 2 := by omega
      have hf := hd (prow (2 * B + 2) (2 * j + 1) (true, false)) (by
        simp only [csRows, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨j, by omega, rfl⟩))
      have := hd_prow (2 * B + 2) p (2 * j + 1) hτ (true, false)
      have h1 := hone _ hτ
      rcases (ones_eq_one_iff _).mp h1 with h | h
      · exact h
      · have h2 : hd2 (false, true) (true, false) = 2 := by simp [hd2]
        have h3 : ones (false, true) = 1 := by simp [ones]
        rw [h, h2, h3] at this
        omega
    refine ⟨(List.range B).map (fun j => (p (2 * j)).1), fun C hC => ?_⟩
    have hcl := hd _ (by
      simp only [csRows, List.mem_append, List.mem_map]
      exact Or.inr ⟨C, hC, rfl⟩)
    have hf := hd_crow B p C hone hforced
    have hpos : 0 < ∑ j ∈ Finset.range B, satAt (fun j => (p (2 * j)).1) C j := by omega
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    have hjB : j < B := Finset.mem_range.mp hj
    unfold satAt at hne
    rcases hq : C[j]? with _ | _ | b
    · simp [List.getD_eq_getElem?_getD, hq] at hne
    · simp [List.getD_eq_getElem?_getD, hq] at hne
    · have hab : (p (2 * j)).1 = b := by
        by_contra hh
        simp [List.getD_eq_getElem?_getD, hq, hh] at hne
      exact ⟨j, b, hq, by simp [hjB, hab]⟩
  · rintro ⟨a, ha⟩
    let q : ℕ → Bool × Bool := fun i =>
      if i % 2 = 1 then (true, false)
      else if i / 2 < B then (a.getD (i / 2) false, !a.getD (i / 2) false) else (true, false)
    have hone : ∀ i < 2 * B + 2, ones (q i) = 1 := by
      intro i _
      simp only [q]
      split_ifs
      · simp [ones]
      · cases a.getD (i / 2) false <;> simp [ones]
      · simp [ones]
    have hforced : ∀ j ≤ B, q (2 * j + 1) = (true, false) := by
      intro j _
      simp [q, show (2 * j + 1) % 2 = 1 by omega]
    refine ⟨ofFn (2 * B + 2) q, ?_, ?_⟩
    · rw [csInst, hZ, length_ofFn, length_ofFn]
    · intro s hs
      have hSq : ∑ i ∈ Finset.range (2 * B + 2), ones (q i) = 2 * B + 2 := by
        rw [Finset.sum_congr rfl (fun i hi => hone i (Finset.mem_range.mp hi))]
        simp
      simp only [csInst] at hs ⊢
      simp only [csRows, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hs
      rcases hs with ((hs | ⟨τ, hτ, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨C, hC, rfl⟩
      · rcases hs with rfl | rfl
        · change hd _ _ ≤ _
          rw [hd_ofFn]
          simp only [hd2_zero]
          omega
        · change hd _ _ ≤ _
          rw [hd_ofFn]
          have : ∑ i ∈ Finset.range (2 * B + 2), hd2 (q i) (true, true) =
              ∑ i ∈ Finset.range (2 * B + 2), 1 := by
            apply Finset.sum_congr rfl
            intro i hi
            have := ones_add_hd2_one (q i)
            have := hone i (Finset.mem_range.mp hi)
            omega
          rw [this]
          simp
      · change hd _ _ ≤ _
        have := hd_prow (2 * B + 2) q τ hτ (true, true)
        have h2 := ones_add_hd2_one (q τ)
        have := hone τ hτ
        omega
      · change hd _ _ ≤ _
        have := hd_prow (2 * B + 2) q (2 * j + 1) (by omega) (true, false)
        rw [hforced j (by omega)] at this
        have := hone (2 * j + 1) (by omega)
        simp [hd2] at *
        omega
      · change hd _ _ ≤ _
        have hf := hd_crow B q C hone hforced
        obtain ⟨j, b, hCj, haj⟩ := ha C hC
        have hjB : j < B := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hCj |>.1) (hφ C hC)
        have h1 : 1 ≤ satAt (fun j => (q (2 * j)).1) C j := by
          have hgd : C.getD j none = some b := by simp [List.getD_eq_getElem?_getD, hCj]
          have hab : a.getD j false = b := by simp [List.getD_eq_getElem?_getD, haj]
          unfold satAt
          rw [hgd]
          simp [q, hjB, haj]
        have h2 : satAt (fun j => (q (2 * j)).1) C j ≤
            ∑ j ∈ Finset.range B, satAt (fun j => (q (2 * j)).1) C j :=
          Finset.single_le_sum (f := fun j => satAt (fun j => (q (2 * j)).1) C j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjB)
        omega

end MetaMathlibExt.Complexity.NPComplete.ClosestString
