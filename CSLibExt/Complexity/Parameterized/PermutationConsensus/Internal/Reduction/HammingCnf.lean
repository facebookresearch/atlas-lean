/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Closest String over the binary alphabet is NP-hard from CNF-SAT

Coordinates are indexed by blocks `Fin (n + 1)`, each of two pairs of two sides: block `j < n`
belongs to the variable `j` and carries its assignment pair `(x_j, ¬x_j)` and a hit pair `(1, 0)`;
block `n` carries two miss pairs `(0, 1)`. Rows of the binary Closest String instance with radius
`B = 2n + 2` (half the length) are the two constant anchors, the pair rows forcing exactly one
true side per pair, the singleton rows forcing the hit and miss pairs, and one row per clause.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.HammingCnf

open Finset

/-- The coordinates: a block, a pair in the block, and a side of the pair. -/
abbrev Idx (n : ℕ) := Fin (n + 1) × Fin 2 × Fin 2

/-- A binary string over the coordinates. -/
abbrev Vert (n : ℕ) := Idx n → Bool

variable {n : ℕ}

/-- Hamming distance. -/
def hdist (c r : Vert n) : ℕ := (univ.filter fun x => c x ≠ r x).card

/-- Number of ones. -/
def wt (c : Vert n) : ℕ := (univ.filter fun x => c x = true).card

/-- Number of common ones. -/
def inter (c r : Vert n) : ℕ := (univ.filter fun x => c x = true ∧ r x = true).card

lemma hdist_add (c r : Vert n) : hdist c r + 2 * inter c r = wt c + wt r := by
  unfold hdist inter wt
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases c x <;> cases r x <;> simp

/-- The all-zero string. -/
def zeroV (n : ℕ) : Vert n := fun _ => false

/-- The all-one string. -/
def oneV (n : ℕ) : Vert n := fun _ => true

/-- Ones exactly on the pair `u` of the block `b`. -/
def pairV (b : Fin (n + 1)) (u : Fin 2) : Vert n := fun x => decide (x.1 = b ∧ x.2.1 = u)

/-- Zeros exactly on the pair `u` of the block `b`. -/
def copairV (b : Fin (n + 1)) (u : Fin 2) : Vert n := fun x => !pairV b u x

/-- A single one. -/
def singleV (x : Idx n) : Vert n := fun y => decide (y = x)

/-- Number of ones of `c` on the pair `u` of the block `b`. -/
def pw (c : Vert n) (b : Fin (n + 1)) (u : Fin 2) : ℕ :=
  (if c (b, u, 0) = true then 1 else 0) + (if c (b, u, 1) = true then 1 else 0)

lemma card_idx : Fintype.card (Idx n) = 4 * (n + 1) := by
  simp [Idx]
  ring

lemma wt_zeroV : wt (zeroV n) = 0 := by simp [wt, zeroV]

lemma wt_oneV : wt (oneV n) = 4 * (n + 1) := by
  simp [wt, oneV, ← card_idx, Finset.card_univ]

lemma hdist_zeroV (c : Vert n) : hdist c (zeroV n) = wt c := by
  have h := hdist_add c (zeroV n)
  have h0 : inter c (zeroV n) = 0 := by simp [inter, zeroV]
  rw [h0, wt_zeroV] at h
  omega

lemma hdist_oneV (c : Vert n) : hdist c (oneV n) + wt c = 4 * (n + 1) := by
  have h := hdist_add c (oneV n)
  have h0 : inter c (oneV n) = wt c := by simp [inter, oneV, wt]
  rw [h0, wt_oneV] at h
  omega

/-- The anchors force a balanced center. -/
lemma anchors_iff (c : Vert n) :
    (hdist c (zeroV n) ≤ 2 * n + 2 ∧ hdist c (oneV n) ≤ 2 * n + 2) ↔ wt c = 2 * n + 2 := by
  rw [hdist_zeroV]
  have := hdist_oneV c
  omega

lemma pairV_eq (b : Fin (n + 1)) (u : Fin 2) :
    (univ.filter fun x => pairV b u x = true) = {(b, u, 0), (b, u, 1)} := by
  ext ⟨b', u', s'⟩
  simp only [mem_filter, mem_univ, true_and, pairV, decide_eq_true_eq, mem_insert, mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    fin_cases s' <;> simp
  · rintro (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩) <;> simp

lemma filter_and_comm' (c r : Vert n) :
    (univ.filter fun x => c x = true ∧ r x = true) =
      (univ.filter fun x => r x = true).filter (fun x => c x = true) := by
  ext x
  simp [and_comm]

lemma wt_pairV (b : Fin (n + 1)) (u : Fin 2) : wt (pairV b u) = 2 := by
  rw [wt, pairV_eq]
  rw [Finset.card_pair]
  simp

lemma inter_pairV (c : Vert n) (b : Fin (n + 1)) (u : Fin 2) : inter c (pairV b u) = pw c b u := by
  rw [inter, filter_and_comm', pairV_eq, pw, Finset.filter_insert, Finset.filter_singleton]
  by_cases h0 : c (b, u, 0) = true <;> by_cases h1 : c (b, u, 1) = true <;> simp [h0, h1]

lemma hdist_pairV (c : Vert n) (b : Fin (n + 1)) (u : Fin 2) :
    hdist c (pairV b u) + 2 * pw c b u = wt c + 2 := by
  have := hdist_add c (pairV b u)
  rwa [inter_pairV, wt_pairV] at this

lemma wt_copairV (b : Fin (n + 1)) (u : Fin 2) : wt (copairV b u) + 2 = 4 * (n + 1) := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Idx n)))
    (fun x => pairV b u x = true)
  have e : (univ.filter fun x => ¬ (pairV b u x = true)) =
      univ.filter fun x => copairV b u x = true := by
    ext x; simp [copairV]
  have hw : (univ.filter fun x => pairV b u x = true).card = 2 := wt_pairV b u
  have hc : (univ : Finset (Idx n)).card = 4 * (n + 1) := by
    rw [Finset.card_univ]; exact card_idx
  rw [e, hw, hc] at h
  unfold wt
  omega

lemma inter_copairV (c : Vert n) (b : Fin (n + 1)) (u : Fin 2) :
    inter c (copairV b u) + pw c b u = wt c := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ.filter fun x => c x = true))
    (fun x => pairV b u x = true)
  have e1 : (univ.filter fun x => c x = true ∧ copairV b u x = true) =
      (univ.filter fun x => c x = true).filter (fun x => ¬ (pairV b u x = true)) := by
    ext x; simp [copairV]
  rw [inter, e1, ← inter_pairV, inter, filter_and_comm' c (pairV b u)] at *
  rw [add_comm]
  simpa [wt, Finset.filter_filter, and_comm] using h

lemma hdist_copairV (c : Vert n) (b : Fin (n + 1)) (u : Fin 2) :
    hdist c (copairV b u) + 2 * inter c (copairV b u) = wt c + wt (copairV b u) :=
  hdist_add c _

lemma wt_singleV (x : Idx n) : wt (singleV x) = 1 := by
  have : (univ.filter fun y => singleV x y = true) = {x} := by
    ext y; simp [singleV]
  rw [wt, this]; rfl

lemma inter_singleV (c : Vert n) (x : Idx n) :
    inter c (singleV x) = if c x = true then 1 else 0 := by
  have : (univ.filter fun y => c y = true ∧ singleV x y = true) =
      (univ.filter fun y => y = x).filter (fun y => c y = true) := by
    ext y; simp [singleV, and_comm]
  rw [inter, this, Finset.filter_eq']
  by_cases h : c x = true <;> simp [h, Finset.filter_singleton]

lemma hdist_singleV (c : Vert n) (x : Idx n) :
    hdist c (singleV x) + 2 * (if c x = true then 1 else 0) = wt c + 1 := by
  have := hdist_add c (singleV x)
  rwa [inter_singleV, wt_singleV] at this

/-- A clause over the variables `0, …, n - 1`: a slot per variable, empty if the variable is
absent and `some β` for the literal `x_j = β`. -/
abbrev Cl (n : ℕ) := Fin n → Option Bool

/-- The bits of the center for the variable `a` in the pair `u`, side `s` of a variable block. -/
def cBit (a : Bool) (u s : Fin 2) : Bool :=
  if u = 0 then decide (a = decide (s = 0)) else decide (s = 0)

/-- The bits of the miss block of the center. -/
def mBitC (s : Fin 2) : Bool := decide (s = 1)

/-- The bits of a clause row for a variable block. -/
def rBit (cl : Option Bool) (u s : Fin 2) : Bool :=
  match cl with
  | none => false
  | some β => decide ((u = 0 ∧ s = if β then 0 else 1) ∨ (u = 1 ∧ s = 0))

/-- The bits of a clause row for the miss block. -/
def mBitR (s : Fin 2) : Bool := decide (s = 0)

/-- The center encoding the assignment `a`. -/
def cOf (a : Fin n → Bool) : Vert n := fun x =>
  if h : x.1.val < n then cBit (a ⟨x.1.val, h⟩) x.2.1 x.2.2 else mBitC x.2.2

/-- The row of a clause. -/
def clauseV (cl : Cl n) : Vert n := fun x =>
  if h : x.1.val < n then rBit (cl ⟨x.1.val, h⟩) x.2.1 x.2.2 else mBitR x.2.2

lemma blockDist (cl : Option Bool) (a : Bool) :
    (∑ u : Fin 2, ∑ s : Fin 2, if cBit a u s ≠ rBit cl u s then 1 else 0) =
      if cl = some a then 0 else 2 := by
  rcases cl with _ | β <;> cases a <;> (try cases β) <;> decide

lemma missDist : (∑ _u : Fin 2, ∑ s : Fin 2, if mBitC s ≠ mBitR s then 1 else 0) = 4 := by
  decide

lemma hdist_cOf_clauseV (a : Fin n → Bool) (cl : Cl n) :
    hdist (cOf a) (clauseV cl) + 2 * (univ.filter fun j => cl j = some (a j)).card = 2 * n + 4 := by
  have h1 : hdist (cOf a) (clauseV cl) =
      ∑ b : Fin (n + 1), ∑ u : Fin 2, ∑ s : Fin 2,
        if cOf a (b, u, s) ≠ clauseV cl (b, u, s) then 1 else 0 := by
    rw [hdist, Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
  rw [h1, Fin.sum_univ_castSucc]
  have h2 : ∀ j : Fin n, (∑ u : Fin 2, ∑ s : Fin 2,
      if cOf a (j.castSucc, u, s) ≠ clauseV cl (j.castSucc, u, s) then 1 else 0) =
      if cl j = some (a j) then 0 else 2 := by
    intro j
    rw [← blockDist (cl j) (a j)]
    simp [cOf, clauseV, j.isLt]
  have h3 : (∑ u : Fin 2, ∑ s : Fin 2,
      if cOf a (Fin.last n, u, s) ≠ clauseV cl (Fin.last n, u, s) then 1 else 0) = 4 := by
    rw [← missDist]
    simp [cOf, clauseV]
  rw [Finset.sum_congr rfl (fun j _ => h2 j), h3, Finset.card_filter]
  have : ∀ j : Fin n, (if cl j = some (a j) then 0 else 2) + 2 * (if cl j
      = some (a j) then 1 else 0)
      = 2 := by
    intro j; split_ifs <;> simp
  have h4 := Finset.sum_congr rfl (fun j (_ : j ∈ (univ : Finset (Fin n))) => this j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
  omega

/-- The forcing rows. -/
def forcingRows (n : ℕ) : List (Vert n) :=
  [zeroV n, oneV n] ++
    (List.finRange (n + 1)).flatMap (fun b =>
      (List.finRange 2).flatMap fun u => [pairV b u, copairV b u]) ++
    (List.finRange n).map (fun j => singleV (j.castSucc, 1, 0)) ++
    [singleV (Fin.last n, 0, 1), singleV (Fin.last n, 1, 1)]

/-- Membership in the forcing rows. -/
def IsForcing (n : ℕ) (r : Vert n) : Prop :=
  r = zeroV n ∨ r = oneV n ∨ (∃ b u, r = pairV b u ∨ r = copairV b u) ∨
    (∃ j : Fin n, r = singleV (j.castSucc, 1, 0)) ∨ r = singleV (Fin.last n, 0, 1) ∨
    r = singleV (Fin.last n, 1, 1)

lemma mem_forcingRows_iff (r : Vert n) : r ∈ forcingRows n ↔ IsForcing n r := by
  simp only [forcingRows, IsForcing, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ((((h | h) | ⟨a, a1, h⟩) | ⟨a, h⟩) | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨a, a1, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (h | h | ⟨a, a1, h⟩ | ⟨j, h⟩ | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr ⟨a, a1, h⟩))
    · exact Or.inl (Or.inr ⟨j, h.symm⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- All rows of the Closest String instance of a CNF. -/
def hamRows (n : ℕ) (φ : List (Cl n)) : List (Vert n) := forcingRows n ++ φ.map clauseV

lemma blockWt (a : Bool) : (∑ u : Fin 2, ∑ s : Fin 2, if cBit a u s = true then 1 else 0) = 2 := by
  cases a <;> decide

lemma missWt : (∑ _u : Fin 2, ∑ s : Fin 2, if mBitC s = true then 1 else 0) = 2 := by decide

lemma wt_cOf (a : Fin n → Bool) : wt (cOf a) = 2 * n + 2 := by
  have h1 : wt (cOf a) = ∑ b : Fin (n + 1), ∑ u : Fin 2, ∑ s : Fin 2,
      if cOf a (b, u, s) = true then 1 else 0 := by
    rw [wt, Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
  rw [h1, Fin.sum_univ_castSucc]
  have h2 : ∀ j : Fin n, (∑ u : Fin 2, ∑ s : Fin 2,
      if cOf a (j.castSucc, u, s) = true then 1 else 0) = 2 := by
    intro j
    have e := blockWt (a j)
    simpa [cOf, j.isLt] using e
  have h3 : (∑ u : Fin 2, ∑ s : Fin 2,
      if cOf a (Fin.last n, u, s) = true then 1 else 0) = 2 := by
    have e := missWt
    simpa [cOf] using e
  rw [Finset.sum_congr rfl (fun j _ => h2 j), h3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma pw_cOf (a : Fin n → Bool) (b : Fin (n + 1)) (u : Fin 2) : pw (cOf a) b u = 1 := by
  unfold pw
  by_cases h : b.val < n
  · have : ∀ (a : Bool) (u : Fin 2), (if cBit a u 0 = true then 1 else 0) +
        (if cBit a u 1 = true then 1 else 0) = 1 := by decide
    simp only [cOf, h, ↓reduceDIte]
    exact this _ _
  · simp only [cOf, h, ↓reduceDIte]
    have : ∀ u : Fin 2, (if mBitC 0 = true then 1 else 0) + (if mBitC 1 = true then 1 else 0)
        = 1 := by decide
    exact this u

lemma pw_eq_one_iff (c : Vert n) (b : Fin (n + 1)) (u : Fin 2) :
    pw c b u = 1 ↔ c (b, u, 0) ≠ c (b, u, 1) := by
  unfold pw
  cases h0 : c (b, u, 0) <;> cases h1 : c (b, u, 1) <;> simp

lemma eq_cOf (c : Vert n) (hpw : ∀ b u, pw c b u = 1)
    (hhit : ∀ j : Fin n, c (j.castSucc, 1, 0) = true)
    (hm0 : c (Fin.last n, 0, 1) = true) (hm1 : c (Fin.last n, 1, 1) = true) :
    c = cOf (fun j => c (j.castSucc, 0, 0)) := by
  funext ⟨b, u, s⟩
  induction b using Fin.lastCases with
  | last =>
    have h0 := (pw_eq_one_iff c (Fin.last n) 0).mp (hpw _ _)
    have h1 := (pw_eq_one_iff c (Fin.last n) 1).mp (hpw _ _)
    fin_cases u <;> fin_cases s <;> simp_all [cOf, mBitC]
  | cast j =>
    have h0 := (pw_eq_one_iff c j.castSucc 0).mp (hpw _ _)
    have h1 := (pw_eq_one_iff c j.castSucc 1).mp (hpw _ _)
    have hh := hhit j
    have x1 : c (j.castSucc, 0, 1) = !c (j.castSucc, 0, 0) := by
      cases ha : c (j.castSucc, 0, 0) <;> cases hb : c (j.castSucc, 0, 1) <;> simp_all
    fin_cases u <;> fin_cases s <;> simp_all [cOf, cBit, j.isLt]

/-- **Closest String is NP-hard from CNF-SAT.** The binary Closest String instance with rows
`hamRows n φ` and radius `2n + 2` has a center iff the CNF `φ` is satisfiable. -/
theorem hamRows_closest_iff (φ : List (Cl n)) :
    (∃ c : Vert n, ∀ r ∈ hamRows n φ, hdist c r ≤ 2 * n + 2) ↔
      ∃ a : Fin n → Bool, ∀ cl ∈ φ, ∃ j, cl j = some (a j) := by
  constructor
  · rintro ⟨c, hc⟩
    have hF : ∀ r ∈ forcingRows n, hdist c r ≤ 2 * n + 2 :=
      fun r hr => hc r (List.mem_append_left _ hr)
    have hwt : wt c = 2 * n + 2 := by
      rw [← anchors_iff]
      exact ⟨hF _ ((mem_forcingRows_iff _).mpr (Or.inl rfl)),
        hF _ ((mem_forcingRows_iff _).mpr (Or.inr (Or.inl rfl)))⟩
    have hpw : ∀ b u, pw c b u = 1 := by
      intro b u
      have h1 := hF (pairV b u) ((mem_forcingRows_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨b, u,
          Or.inl rfl⟩))))
      have h2 := hF (copairV b u) ((mem_forcingRows_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨b, u,
          Or.inr rfl⟩))))
      have e1 := hdist_pairV c b u
      have e2 := hdist_copairV c b u
      have e3 := inter_copairV c b u
      have e4 := wt_copairV (n := n) b u
      omega
    have hs : ∀ x : Idx n, singleV x ∈ forcingRows n → c x = true := by
      intro x hx
      have h := hF _ hx
      have e := hdist_singleV c x
      by_contra hcx
      simp only [Bool.not_eq_true] at hcx
      simp [hcx] at e
      omega
    have hhit : ∀ j : Fin n, c (j.castSucc, 1, 0) = true := fun j =>
      hs _ ((mem_forcingRows_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))))
    have hm0 : c (Fin.last n, 0, 1) = true :=
      hs _ ((mem_forcingRows_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hm1 : c (Fin.last n, 1, 1) = true :=
      hs _ ((mem_forcingRows_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    have hceq := eq_cOf c hpw hhit hm0 hm1
    refine ⟨fun j => c (j.castSucc, 0, 0), fun cl hcl => ?_⟩
    have h := hc (clauseV cl) (List.mem_append_right _ (List.mem_map.mpr ⟨cl, hcl, rfl⟩))
    rw [hceq] at h
    have e := hdist_cOf_clauseV (fun j => c (j.castSucc, 0, 0)) cl
    by_contra hno
    push Not at hno
    have : (univ.filter fun j => cl j = some (c (j.castSucc, 0, 0))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      exact hno j
    omega
  · rintro ⟨a, ha⟩
    refine ⟨cOf a, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · have hw := wt_cOf a
      have hp := pw_cOf a
      rcases (mem_forcingRows_iff _).mp hr with h | h | ⟨b, u, h | h⟩ | ⟨j, h⟩ | h | h
      · subst h; exact ((anchors_iff _).mpr hw).1
      · subst h; exact ((anchors_iff _).mpr hw).2
      · subst h
        have e := hdist_pairV (cOf a) b u
        rw [hp, hw] at e
        omega
      · subst h
        have e2 := hdist_copairV (cOf a) b u
        have e3 := inter_copairV (cOf a) b u
        have e4 := wt_copairV (n := n) b u
        rw [hp, hw] at *
        omega
      · subst h
        have e := hdist_singleV (cOf a) (j.castSucc, 1, 0)
        have : cOf a (j.castSucc, 1, 0) = true := by simp [cOf, cBit, j.isLt]
        rw [ite_eq_left this, hw] at e
        omega
      · subst h
        have e := hdist_singleV (cOf a) (Fin.last n, 0, 1)
        have : cOf a (Fin.last n, 0, 1) = true := by simp [cOf, mBitC]
        rw [ite_eq_left this, hw] at e
        omega
      · subst h
        have e := hdist_singleV (cOf a) (Fin.last n, 1, 1)
        have : cOf a (Fin.last n, 1, 1) = true := by simp [cOf, mBitC]
        rw [ite_eq_left this, hw] at e
        omega
    · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hr
      obtain ⟨j, hj⟩ := ha cl hcl
      have e := hdist_cOf_clauseV a cl
      have : 1 ≤ (univ.filter fun j => cl j = some (a j)).card :=
        Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      omega

end Cslib.Complexity.PermutationConsensus.HammingCnf
