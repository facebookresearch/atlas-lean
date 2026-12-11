/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Testing the absence of constant restrictions on a truth table -/

@[expose] public section

namespace RestrictionTableTest

open Finset

variable {n : ℕ}
local notation "Bits" => Fin n → Bool
local notation "Mask" => Fin n → Option Bool

/-- **Rows of a truth table compatible with a partial assignment.**
For an $n$-coordinate mask taking values zero, one or free, keep just those binary rows agreeing
at every fixed coordinate. Free coordinates impose no condition. The all-fixed mask selects
one row and the all-free mask selects every row.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.2, Example 22.5, p. 439, restricts input bits to all choices
of fixed values. Here each restriction is encoded as a ternary mask. -/
def face (r : Mask) : Finset Bits := univ.filter fun x => ∀ i, r i = none ∨ r i = some (x i)

private abbrev free (r : Mask) := (univ.filter fun i => r i = none).card

/-- **Truth-table test for nonconstant restrictions.**
For every partial assignment leaving at least $k$ of $n$ input coordinates free, demand both
a zero and a one among its compatible truth-table rows. For $k=0$ there are singleton faces,
so no table passes. For $k>n$ there are no qualifying faces and the test is vacuous.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.2, Example 22.5, p. 439, enumerates partial assignments
fixing at most $n-n^\epsilon$ bits to test the displayed property of the table. We parameterize
the required number of free bits by an integer $k$, corresponding to rounding $n^\epsilon$ up. -/
def check (k : ℕ) (f : Bits → Bool) : Bool := decide (∀ r : Mask,
    k ≤ (univ.filter fun i => r i = none).card → ∀ b : Bool, ∃ x ∈ face r, f x = b)

/-- **A failing assignment is exactly a monochromatic face of the required size.**
An $n$-bit truth table fails the test precisely when some mask with at least $k$
free coordinates leaves it identically zero or identically one. Equivalently,
the complement of the failure condition is a conjunction of two clauses per qualifying mask:
one clause reads its compatible entries positively and one reads them negatively.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.2, Example 22.5, p. 439, characterizes passing by absence
of a constant restricted function. The equivalent pair of clauses is specified here. -/
theorem rejects_iff (k : ℕ) (f : Bits → Bool) : check k f = false ↔
    ∃ r : Mask, k ≤ (univ.filter fun i => r i = none).card ∧
      ∃ b : Bool, ∀ x ∈ face r, f x = b := by
  simp only [check, decide_eq_false_iff_not]
  constructor
  · intro hn
    push Not at hn
    obtain ⟨r,hr,b,hb⟩ := hn
    exact ⟨r,hr,!b,fun x hx => Bool.eq_not_of_ne (hb x hx)⟩
  · rintro ⟨r,hr,b,hb⟩ h
    obtain ⟨x,hx,he⟩ := h r hr (!b)
    have := hb x hx
    cases b <;> simp_all

/-- **Polynomial wire bound for the restriction test on the full truth table.**
Count one literal for each compatible assignment in each of the two clauses of every qualifying
mask on $n$ bits. The number of occurrences is at most $2(2^n)^3$, including repeated uses of
a table entry in different clauses. This is an unbounded-fan-in AND of ORs with complemented
input literals; the bound counts wires going into clauses, not machine steps or uniformity.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.2, Example 22.5, p. 439, asserts constructivity polynomial
in the truth-table length and notes constant-depth constructivity. The explicit literal count
for the enumerated face clauses is derived here. -/
theorem literal_bound (n k : ℕ) :
    (∑ r ∈ (univ : Finset (Fin n → Option Bool)).filter
      (fun r => k ≤ (univ.filter fun i => r i = none).card),
      2 * (face r).card)
      ≤ 2 * ((2 : ℕ)^n)^3 := by
  have h (r : Fin n → Option Bool) : 2 * (face r).card ≤ 2 * 2^n := by
    have := (face r).card_le_univ
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at this
    omega
  calc _ ≤ ∑ _r ∈ (univ : Finset (Fin n → Option Bool)).filter (fun r => k ≤ free r), 2 * 2^n :=
            sum_le_sum fun r _ => h r
       _ ≤ 3^n * (2 * 2^n) := by
            rw [sum_const, nsmul_eq_mul]
            apply Nat.mul_le_mul_right
            let S := (univ : Finset (Fin n → Option Bool)).filter (fun r => k ≤ free r)
            simpa using S.card_le_univ
       _ ≤ 2 * ((2 : ℕ)^n)^3 := by
            have hpow := Nat.pow_le_pow_left (show 3 ≤ 4 by decide) n
            calc 3^n * (2 * 2^n) ≤ 4^n * (2 * 2^n) := Nat.mul_le_mul_right _ hpow
                 _ = _ := by
                   rw [show (4 : ℕ)^n = (2^n)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl]
                   ring

/-- **Parity survives every restriction with a free coordinate.**
For $n$-bit parity (one when the number of true bits is odd), the restriction test passes
exactly for $k>0$. With any free coordinate its two settings produce opposite outputs; at zero
threshold an all-fixed mask prevents passage. This includes width zero and the vacuous case
$k>n$; it is not a lower-bound theorem about a class of circuits.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.2, Example 22.5, p. 439, states that parity lacks the
constant-restriction property at the indicated cutoff. Here the allowable integer cutoffs
and both boundary cases are explicit. -/
theorem parity_passes (n k : ℕ) :
    check k (fun x : Fin n → Bool => decide ((univ.filter fun i => x i).card % 2 = 1)) = true ↔
      0 < k := by
  let f (x : Fin n → Bool) := decide ((univ.filter fun i => x i).card % 2 = 1)
  change decide (∀ r : Fin n → Option Bool, k ≤ free r → ∀ b, ∃ x ∈ face r, f x = b) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro hp
    by_contra! hk
    obtain rfl : k = 0 := by omega
    let r : Fin n → Option Bool := fun _ => some false
    obtain ⟨x,hx,hf⟩ := hp r (Nat.zero_le _) true
    have hx' : x = fun _ => false := by
      funext i
      have hi := (mem_filter.mp hx).2 i
      change some false = none ∨ some false = some (x i) at hi
      exact (Option.some.inj (hi.resolve_left (by decide))).symm
    simp [hx',f] at hf
  · intro hk r hr b
    have hpos : 0 < free r := lt_of_lt_of_le hk hr
    obtain ⟨i,hi⟩ := card_pos.mp hpos
    have hri : r i = none := (mem_filter.mp hi).2
    let x (j : Fin n) := (r j).getD false
    let y (j : Fin n) := if j = i then true else x j
    have hx : x ∈ face r := by
      refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
      cases hj : r j <;> simp [x,hj]
    have hy : y ∈ face r := by
      refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
      by_cases h : j = i
      · subst j; exact Or.inl hri
      · simpa [y,h] using (mem_filter.mp hx).2 j
    have hni : i ∉ univ.filter fun j => x j := by simp [x,hri]
    have hset : (univ.filter fun j => y j) = insert i (univ.filter fun j => x j) := by
      ext j; by_cases he : j = i <;> simp [y,he]
    have hne : f x ≠ f y := by
      dsimp [f]
      rw [hset,card_insert_of_notMem hni, decide_eq_decide]
      omega
    by_cases he : f x = b
    · exact ⟨x,hx,he⟩
    · have cover : ∀ a c v : Bool, a ≠ c → a ≠ v → c = v := by decide
      exact ⟨y,hy,cover _ _ _ hne he⟩

private theorem face_card (r : Mask) : (face r).card = 2 ^ free r := by
  let S := univ.filter fun i => r i = none
  let e : (S → Bool) ≃ (face r) := {
    toFun := fun z => ⟨fun i => if h : i ∈ S then z ⟨i,h⟩ else (r i).getD false, by
      refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
      cases he : r i <;> simp [S,he]⟩
    invFun := fun x i => x.val i.val
    left_inv := fun z => by funext i; simp [i.prop]
    right_inv := fun x => by
      apply Subtype.ext
      funext i
      by_cases h : i ∈ S
      · simp [h]
      · have hi := (mem_filter.mp x.prop).2 i
        have hn : r i ≠ none := by simpa [S] using h
        simp [h, hi.resolve_left hn] }
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using (Fintype.card_congr e).symm

/-- **Counting truth tables rejected by the face test.**
For $n$ bits and free-coordinate threshold $k$, at most
$3^n\,2\,2^{\max(2^n-2^k,0)}$ tables fail. For $k\le n$, dividing by the total number
of tables gives a rejection fraction at most $2\cdot3^n/2^{2^k}$. This is a union bound, not
an assertion that different failures are disjoint; the difference in the exponent is truncated.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.2, Example 22.5, p. 439, states that almost all functions pass
at its cutoff and leaves the probability calculation to the reader. This explicit finite count
is proved here for the restriction test, not quoted as a formula in the source. -/
theorem rejected_count (n k : ℕ) :
    (univ.filter fun f : (Fin n → Bool) → Bool => check k f = false).card ≤
      3^n * (2 * 2^(2^n - 2^k)) := by
  classical
  let masks := (univ : Finset (Fin n → Option Bool)).filter fun r => k ≤ free r
  let bad (r : Fin n → Option Bool) (b : Bool) :=
    univ.filter fun f : (Fin n → Bool) → Bool => ∀ x ∈ face r, f x = b
  have bound (r : Fin n → Option Bool) (hr : r ∈ masks) (b : Bool) :
      (bad r b).card ≤ 2^(2^n - 2^k) := by
    let restrict (f : bad r b) (x : ↥((face r)ᶜ)) := f.val x.val
    have hin : Function.Injective restrict := by
      intro f g he
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ face r
      · exact ((mem_filter.mp f.prop).2 x hx).trans ((mem_filter.mp g.prop).2 x hx).symm
      · exact congrFun he ⟨x,mem_compl.mpr hx⟩
    have h := Fintype.card_le_of_injective restrict hin
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,card_compl,Fintype.card_fin,
      face_card] at h
    have hk := (mem_filter.mp hr).2
    have hsize := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hsize _))
  have cover : (univ.filter fun f : (Fin n → Bool) → Bool => check k f = false) ⊆
      masks.biUnion (fun r => bad r false ∪ bad r true) := by
    intro f hf
    obtain ⟨r,hr,b,hb⟩ := (rejects_iff k f).mp (mem_filter.mp hf).2
    refine mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,?_⟩
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hb⟩)
  calc _ ≤ _ := card_le_card cover
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _r ∈ masks, 2 * 2^(2^n - 2^k) := by
            apply sum_le_sum
            intro r hr
            rw [two_mul]
            exact (card_union_le _ _).trans (Nat.add_le_add (bound r hr false) (bound r hr true))
       _ ≤ _ := by
            rw [sum_const,Nat.nsmul_eq_mul]
            exact Nat.mul_le_mul_right _ (by simpa using masks.card_le_univ)

end RestrictionTableTest
