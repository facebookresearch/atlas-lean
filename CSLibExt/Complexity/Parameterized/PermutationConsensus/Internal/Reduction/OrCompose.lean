/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DenseSAT
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-! # OR-composition of dense CNF-SAT instances

A list of dense CNF formulas is padded with unsatisfiable formulas to a power `2^h` of formulas,
every clause of the formula number `k` receives `h` leading selector slots forbidding every value
of the selector bits except `k`, and every clause is padded to a common width.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.OrCompose

open Cslib.Complexity.DenseSAT

/-- The selector slots of the formula number `k`: slot `j` is the literal
`z_j = ¬ (bit j of k)`. -/
def selSlots (h k : ℕ) : Clause := (List.range h).map fun j => some (!k.testBit j)

/-- Pad a clause with empty slots to width `W`. -/
def padClause (W : ℕ) (c : Clause) : Clause := c ++ List.replicate (W - c.length) none

/-- The clauses of the formulas `fs`, each guarded by the selector of its position. -/
def taggedClauses (h W : ℕ) (fs : List CNF) : CNF :=
  (fs.zipIdx).flatMap fun p => p.1.map fun c => selSlots h p.2 ++ padClause W c

/-- Pad the list of formulas with the unsatisfiable formula consisting of one empty clause up to
`2 ^ h` formulas. -/
def padFormulas (h : ℕ) (fs : List CNF) : List CNF := fs ++ List.replicate (2 ^ h - fs.length) [[]]

/-- The maximum bit length of the instances. -/
def widthOf (xs : List (List Bool)) : ℕ := (xs.map List.length).foldl max 0

/-- The OR-composition of a list of dense CNF instances: the number of slots and the formula. -/
def compose (xs : List (List Bool)) : ℕ × CNF :=
  let h := Nat.size xs.length
  let W := widthOf xs
  (h + W, taggedClauses h W (padFormulas h (xs.map decodeCNF)))

/-- The number whose binary digits are the given bits (least significant first). -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * natOfBits l + b.toNat

lemma natOfBits_lt (l : List Bool) : natOfBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [natOfBits]
  | cons b l ih =>
    simp only [natOfBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma natOfBits_testBit (l : List Bool) (j : ℕ) : (natOfBits l).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp [natOfBits]
  | cons b l ih =>
    cases j with
    | zero => cases b <;> simp [natOfBits, Nat.testBit_zero]
    | succ j =>
      have : natOfBits (b :: l) = 2 * natOfBits l + b.toNat := rfl
      have e : ∀ n : ℕ, (2 * n + b.toNat) / 2 = n := by
        cases b
        · intro n; simp
        · intro n; simp; omega
      rw [this, Nat.testBit_succ, e, ih]
      simp

lemma getElem?_selSlots (h k j : ℕ) :
    (selSlots h k)[j]? = if j < h then some (some (!k.testBit j)) else none := by
  unfold selSlots
  by_cases hj : j < h <;> simp [hj]

lemma length_selSlots (h k : ℕ) : (selSlots h k).length = h := by simp [selSlots]

lemma clauseSat_tagged (h W k : ℕ) (c : Clause) (a : List Bool) :
    clauseSat (selSlots h k ++ padClause W c) a ↔
      (∃ j, j < h ∧ a[j]? = some (!k.testBit j)) ∨ clauseSat c (a.drop h) := by
  unfold clauseSat
  constructor
  · rintro ⟨j, b, hj, ha⟩
    by_cases hjh : j < h
    · left
      refine ⟨j, hjh, ?_⟩
      rw [List.getElem?_append_left (by rw [length_selSlots]; exact hjh), getElem?_selSlots] at hj
      simp only [hjh, ↓reduceIte, Option.some.injEq] at hj
      rw [ha, ← hj]
    · right
      rw [List.getElem?_append_right (by rw [length_selSlots]; omega), length_selSlots] at hj
      refine ⟨j - h, b, ?_, ?_⟩
      · unfold padClause at hj
        by_cases hc : j - h < c.length
        · rwa [List.getElem?_append_left hc] at hj
        · rw [List.getElem?_append_right (by omega)] at hj
          simp [List.getElem?_replicate] at hj
      · rw [List.getElem?_drop]
        convert ha using 2
        omega
  · rintro (⟨j, hj, ha⟩ | ⟨j, b, hc, ha⟩)
    · refine ⟨j, !k.testBit j, ?_, ha⟩
      rw [List.getElem?_append_left (by rw [length_selSlots]; exact hj), getElem?_selSlots]
      simp [hj]
    · refine ⟨h + j, b, ?_, ?_⟩
      · rw [List.getElem?_append_right (by rw [length_selSlots]; omega), length_selSlots]
        simp only [Nat.add_sub_cancel_left]
        unfold padClause
        have hjc : j < c.length := by
          by_contra hcon
          rw [List.getElem?_eq_none (by omega)] at hc
          simp at hc
        rwa [List.getElem?_append_left hjc]
      · rw [List.getElem?_drop] at ha
        convert ha using 2

lemma mem_taggedClauses (h W : ℕ) (fs : List CNF) (c' : Clause) :
    c' ∈ taggedClauses h W fs ↔
      ∃ k φ c, fs[k]? = some φ ∧ c ∈ φ ∧ c' = selSlots h k ++ padClause W c := by
  unfold taggedClauses
  simp only [List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨φ, k⟩, hk, c, hc, rfl⟩
    exact ⟨k, φ, c, hk, hc, rfl⟩
  · rintro ⟨k, φ, c, hk, hc, rfl⟩
    exact ⟨⟨φ, k⟩, hk, c, hc, rfl⟩

lemma length_padFormulas (h : ℕ) (fs : List CNF) (hfs : fs.length ≤ 2 ^ h) :
    (padFormulas h fs).length = 2 ^ h := by
  simp [padFormulas]; omega

lemma getElem?_padFormulas_lt (h : ℕ) (fs : List CNF) (k : ℕ) (hk : k < fs.length) :
    (padFormulas h fs)[k]? = fs[k]? := by
  simp [padFormulas, List.getElem?_append_left hk]

lemma getElem?_padFormulas_ge (h : ℕ) (fs : List CNF) (k : ℕ) (hk : fs.length ≤ k)
    (hk' : k < 2 ^ h) : (padFormulas h fs)[k]? = some [[]] := by
  simp only [padFormulas]
  rw [List.getElem?_append_right hk]
  simp [List.getElem?_replicate]
  omega

lemma testBit_eq_of_lt {h k k' : ℕ} (hk : k < 2 ^ h) (hk' : k' < 2 ^ h)
    (hall : ∀ j, j < h → k.testBit j = k'.testBit j) : k = k' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < h
  · exact hall j hj
  · have h1 : k.testBit j = false :=
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : k'.testBit j = false :=
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hk' (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]

lemma length_lt_two_pow_size (t : ℕ) : t < 2 ^ Nat.size t := Nat.lt_size_self t

/-- **The OR-composition is satisfiable exactly when some instance is.** -/
theorem compose_sat (xs : List (List Bool)) :
    (∃ a : List Bool, cnfSat (compose xs).2 a) ↔ ∃ x ∈ xs, SAT x := by
  set h := Nat.size xs.length with hh
  set W := widthOf xs
  set fs := xs.map decodeCNF with hfs
  have hflen : fs.length = xs.length := by simp [hfs]
  have ht : fs.length < 2 ^ h := by rw [hflen]; exact Nat.lt_size_self _
  have hplen := length_padFormulas h fs ht.le
  have hsat : compose xs = (h + W, taggedClauses h W (padFormulas h fs)) := rfl
  rw [hsat]
  change (∃ a : List Bool, cnfSat (taggedClauses h W (padFormulas h fs)) a) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    -- the selected formula
    let bits : List Bool := (List.range h).map fun j => decide (a[j]? = some true)
    have hbl : bits.length = h := by simp [bits]
    let k := natOfBits bits
    have hk : k < 2 ^ h := by have := natOfBits_lt bits; rwa [hbl] at this
    have hkbit : ∀ j, j < h → k.testBit j = decide (a[j]? = some true) := by
      intro j hj
      simp [k, natOfBits_testBit, bits, List.getD_eq_getElem?_getD, hj]
    obtain ⟨φ, hφ⟩ : ∃ φ, (padFormulas h fs)[k]? = some φ := by
      refine ⟨(padFormulas h fs)[k]'(by omega), ?_⟩
      exact List.getElem?_eq_getElem (by omega)
    have hcl : ∀ c ∈ φ, clauseSat c (a.drop h) := by
      intro c hc
      have hmem : selSlots h k ++ padClause W c ∈ taggedClauses h W (padFormulas h fs) :=
        (mem_taggedClauses _ _ _ _).mpr ⟨k, φ, c, hφ, hc, rfl⟩
      have := ha _ hmem
      rw [clauseSat_tagged] at this
      rcases this with ⟨j, hj, hja⟩ | h2
      · exfalso
        rw [hkbit j hj] at hja
        cases hx : a[j]? <;> simp [hx] at hja
      · exact h2
    by_cases hkt : k < fs.length
    · rw [getElem?_padFormulas_lt h fs k hkt] at hφ
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ xs, decodeCNF x = φ := by
        have : (xs.map decodeCNF)[k]? = some φ := hφ
        rw [List.getElem?_map] at this
        obtain ⟨x, hx, hxφ⟩ := Option.map_eq_some_iff.mp this
        exact ⟨x, List.mem_of_getElem? hx, hxφ⟩
      exact ⟨x, hx, a.drop h, hcl⟩
    · exfalso
      rw [getElem?_padFormulas_ge h fs k (by omega) hk] at hφ
      cases hφ
      exact clauseSat_nil _ (hcl [] (by simp))
  · rintro ⟨x, hx, a₀, ha₀⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    have hkt : k < fs.length := by
      rw [hflen]; exact (List.getElem?_eq_some_iff.mp hk).1
    let bits : List Bool := (List.range h).map fun j => k.testBit j
    have hbl : bits.length = h := by simp [bits]
    refine ⟨bits ++ a₀, ?_⟩
    intro c' hc'
    obtain ⟨k', φ, c, hφ, hc, rfl⟩ := (mem_taggedClauses _ _ _ _).mp hc'
    rw [clauseSat_tagged]
    have hk'lt : k' < 2 ^ h := by
      have := (List.getElem?_eq_some_iff.mp hφ).1
      omega
    by_cases hkk : k' = k
    · subst hkk
      right
      rw [List.drop_left' hbl]
      rw [getElem?_padFormulas_lt h fs k' hkt] at hφ
      have : fs[k']? = some (decodeCNF x) := by simp [hfs, hk]
      rw [this] at hφ
      cases hφ
      exact ha₀ c hc
    · left
      have hkl : k < 2 ^ h := lt_trans hkt ht
      obtain ⟨j, hj, hne⟩ : ∃ j, j < h ∧ k.testBit j ≠ k'.testBit j := by
        by_contra hcon
        push Not at hcon
        exact hkk (testBit_eq_of_lt hk'lt hkl (fun j hj => (hcon j hj).symm))
      refine ⟨j, hj, ?_⟩
      rw [List.getElem?_append_left (by omega)]
      simp only [bits, List.getElem?_map, List.getElem?_range hj, Option.map_some]
      congr 1
      cases hk1 : k.testBit j <;> cases hk2 : k'.testBit j <;> simp_all

lemma length_decodeAux_le (r : List Bool) (cur : Clause) :
    ∀ c ∈ decodeAux r cur, c.length ≤ cur.length + r.length := by
  induction r, cur using decodeAux.induct with
  | case1 r cur ih =>
    intro c hc
    simp only [decodeAux, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · have := ih c hc
      simp only [List.length_nil] at this
      simp only [List.length_cons]
      omega
  | case2 r cur ih =>
    intro c hc
    simp only [decodeAux] at hc
    have := ih c hc
    simp only [List.length_cons] at this ⊢
    omega
  | case3 s r cur ih =>
    intro c hc
    simp only [decodeAux] at hc
    have := ih c hc
    simp only [List.length_cons] at this ⊢
    omega
  | case4 r cur h1 h2 h3 =>
    intro c hc
    simp [decodeAux] at hc

lemma length_decodeCNF_le (x : List Bool) : ∀ c ∈ decodeCNF x, c.length ≤ x.length := by
  intro c hc
  have := length_decodeAux_le x [] c hc
  simpa using this

/-- A dense clause as a clause over exactly `n` slots. -/
def toSlots (n : ℕ) (c : Clause) : Fin n → Option Bool := fun j => (c[j.val]?).getD none

/-- Dense satisfiability of a CNF all of whose clauses have at most `n` slots is the existence of
an assignment of the `n` variables. -/
theorem sat_iff_slots (n : ℕ) (φ : CNF) (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (∃ a : List Bool, cnfSat φ a) ↔
      ∃ a' : Fin n → Bool, ∀ c ∈ φ, ∃ j : Fin n, toSlots n c j = some (a' j) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun c hc => ?_⟩
    obtain ⟨j, b, hj, haj⟩ := ha c hc
    have hjn : j < n := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (hφ c hc)
    refine ⟨⟨j, hjn⟩, ?_⟩
    simp [toSlots, hj, List.getD_eq_getElem?_getD, haj]
  · rintro ⟨a', ha'⟩
    refine ⟨List.ofFn a', fun c hc => ?_⟩
    obtain ⟨j, hj⟩ := ha' c hc
    refine ⟨j.val, a' j, ?_, by simp⟩
    unfold toSlots at hj
    rcases hc' : c[j.val]? with _ | s
    · simp [hc'] at hj
    · have hj' : s = a' j := by simpa [hc'] using hj
      rw [hj']

end Cslib.Complexity.PermutationConsensus.OrCompose
