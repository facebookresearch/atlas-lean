/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-!
# The full and primitive representation numbers at discriminant minus eighty-four
-/

namespace MinusEightyFour
open Finset
open scoped NumberField
private def form {R : Type*} [CommRing R] (i : Fin 4) (x y : R) : R :=
  (![x ^ 2 + 21 * y ^ 2, 2 * x ^ 2 + 2 * x * y + 11 * y ^ 2, 3 * x ^ 2 + 7 * y ^ 2,
        5 * x ^ 2 + 4 * x * y + 5 * y ^ 2] :
      Fin 4 → R)
    i

private def cell (i : Fin 4) : Finset (ZMod 84) :=
  (![{ 1, 25, 37 }, { 11, 23, 71 }, { 19, 31, 55 }, { 5, 17, 41 }] :
      Fin 4 → Finset (ZMod 84))
    i

private lemma separate : ∀ i j : Fin 4, ∀ z : ZMod 84, z ∈ cell i → z ∈ cell j → i = j :=
  by decide +kernel

private lemma castF {R : Type*} [CommRing R] (i : Fin 4) (x y : ℤ) :
    ((form i x y : ℤ) : R) = form i (x : R) (y : R) := by fin_cases i <;> simp [form]

private def allowed (i : Fin 4) (k : ℕ) (r : ZMod k) : Prop :=
  ∃ x y : ZMod k, form i x y = r

private lemma cells (i : Fin 4) (n : ℕ) (h : n.Coprime 84) (x y : ℤ)
    (eq : form i x y = n) : (n : ZMod 84) ∈ cell i := by
  have mk (d : ℕ) : allowed i d (n : ZMod d) :=
    ⟨x, y, by rw [← castF, eq, Int.cast_natCast]⟩
  let u := ZMod.unitOfCoprime n h
  have table :
    ∀ i : Fin 4,
      ∀ z : (ZMod 84)ˣ,
        allowed i 4 (ZMod.castHom (by decide) (ZMod 4) z.val) →
          allowed i 3 (ZMod.castHom (by decide) (ZMod 3) z.val) →
            allowed i 7 (ZMod.castHom (by decide) (ZMod 7) z.val) → z.val ∈ cell i :=
    by unfold allowed; decide +kernel
  apply table i u <;> change allowed i _ (ZMod.castHom _ _ (n : ZMod 84)) <;>
      rw [map_natCast] <;>
    exact mk _

private lemma squareOrders :
    (∀ i : Fin 4,
        ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
          M.det = -1 ∧
            ∀ x y : ℤ,
              form i (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = form i x y) ∧
      Nat.card { u : ℤ × ℤ // form 0 u.1 u.2 = 1 } = 2 := by
  constructor
  · intro i
    let m : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![!![1, 0; 0, -1], !![-1, -1; 0, 1], !![1, 0; 0, -1], !![0, 1; 1, 0]]
    refine ⟨m i, ?_, ?_⟩
    · fin_cases i <;> decide
    · intro x y; fin_cases i <;> dsimp [m, form] <;> ring
  · classical
    let s : Finset (ℤ × ℤ) := {(1, 0), (-1, 0)}
    have test (z : ℤ × ℤ) : form 0 z.1 z.2 = 1 ↔ z ∈ s := by
      rcases z with ⟨x, y⟩; change x ^ 2 + 21 * y ^ 2 = 1 ↔ _
      simp only [s, mem_insert, mem_singleton, Prod.mk.injEq]; constructor
      · intro h
        have e : y = 0 := by
          by_contra n; have h1 := sq_pos_of_ne_zero n
          nlinarith [sq_nonneg x]
        subst y; simpa using h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
    rw [Nat.card_congr (Equiv.subtypeEquivRight test), Nat.card_eq_fintype_card,
      Fintype.card_coe]
    decide

private abbrev P (n : ℕ) :=
  ↥n.primeFactors

private abbrev E {n : ℕ} (p : P n) : ℕ :=
  n.factorization p.val

private abbrev split (p : ℕ) : Prop :=
  IsSquare (-21 : ZMod p)

private abbrev choice (s : Prop) (e : ℕ) :=
  { v : ℕ × ℕ // v.1 + v.2 = e ∧ (¬s → v.1 = v.2) }

private abbrev clean {s : Prop} {e : ℕ} (v : choice s e) : Prop :=
  v.val.1 = 0 ∨ v.val.2 = 0

private abbrev alloc (n : ℕ) :=
  ∀ p : P n, choice (split p.val) (E p)

private noncomputable def localCount (s : Prop) (e : ℕ) : ℕ := by
  classical exact if s then e + 1 else if Even e then 1 else 0

private lemma placeCount (s : Prop) (e : ℕ) : Nat.card (choice s e) = localCount s e := by
  classical
  by_cases h : s
  · let eq : choice s e ≃ Fin (e + 1) :=
      { toFun := fun v => ⟨v.val.1, by have := v.prop.1; omega⟩,
        invFun := fun j =>
          ⟨(j.val, e - j.val), by have := j.isLt; exact ⟨by omega, fun n => (n h).elim⟩⟩,
        left_inv := by
          rintro ⟨⟨a, b⟩, w⟩; apply Subtype.ext; change (a, e - a) = (a, b)
          have z : a + b = e := w.1; exact Prod.ext rfl (by omega),
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eq, Nat.card_fin, localCount, ite_eq_left h]
  · by_cases ev : Even e
    · obtain ⟨m, hm⟩ := ev
      have eq : choice s e ≃ Unit :=
        { toFun := fun _ => (), invFun := fun _ => ⟨(m, m), hm.symm, fun _ => rfl⟩,
          right_inv := fun _ => rfl,
          left_inv := by
            rintro ⟨⟨a, b⟩, hab, ab⟩; apply Subtype.ext
            change (m, m) = (a, b); have := ab h; dsimp at *
            exact Prod.ext (by omega) (by omega) }
      rw [Nat.card_congr eq, Nat.card_unique, localCount, ite_eq_right h,
        ite_eq_left ⟨m, hm⟩]
    · have no : IsEmpty (choice s e) :=
        ⟨fun v => ev ⟨v.val.1, by have eq := v.prop.2 h; have a := v.prop.1; omega⟩⟩
      rw [Nat.card_of_isEmpty, localCount, ite_eq_right h, ite_eq_right ev]

private lemma primitiveCount (s : Prop) [Decidable s] (e : ℕ) (ep : 0 < e) :
    Nat.card { v : choice s e // clean v } = if s then 2 else 0 := by
  classical
  by_cases h : s
  · let eq : { v : choice s e // clean v } ≃ Bool :=
      { toFun := fun v => decide (v.val.val.1 = 0),
        invFun := fun b =>
          if b then ⟨⟨(0, e), by simp [h]⟩, Or.inl rfl⟩
          else ⟨⟨(e, 0), by simp [h]⟩, Or.inr rfl⟩,
        right_inv := by intro b; cases b <;> simp [ep.ne'],
        left_inv := by
          rintro ⟨⟨⟨a, b⟩, eq, _⟩, pr⟩; change a = 0 ∨ b = 0 at pr
          change a + b = e at eq; rcases pr with z | z <;> subst_vars <;> simp_all }
    rw [Nat.card_congr eq, Nat.card_eq_fintype_card, ite_eq_left h]; decide
  · have no : IsEmpty { v : choice s e // clean v } :=
      ⟨fun v => by
        have eq := v.val.prop.1; have a := v.val.prop.2 h
        rcases v.prop with z | z <;> omega⟩
    rw [Nat.card_of_isEmpty, ite_eq_right h]

private abbrev raw (n : ℕ) :=
  { v : P n → ℕ × ℕ // ∀ p, ¬split p.val → (v p).1 = (v p).2 }

private abbrev Rep (n : ℕ) (i : Fin 4) :=
  { z : ℤ × ℤ // form i z.1 z.2 = n }

private abbrev All (n : ℕ) :=
  Σ i : Fin 4, Rep n i

private def primitive {n : ℕ} (v : All n) : Prop :=
  IsCoprime v.2.val.1 v.2.val.2

private def good {n : ℕ} (v : alloc n) : Prop :=
  ∀ p, clean (v p)

private lemma localize {n : ℕ} {J : Type*} (norm : J → ℕ) (e : J ≃ raw n) (hn : n ≠ 0)
    (pos : ∀ I, norm I ≠ 0)
    (vals :
      ∀ I (p : P n), (norm I).factorization p.val = ((e I).val p).1 + ((e I).val p).2)
    (off : ∀ I p, p ∉ n.primeFactors → (norm I).factorization p = 0) :
    ∃ b : { I : J // norm I = n } ≃ alloc n, ∀ x p, (b x p).val = (e x.val).val p := by
  have test (I : J) : norm I = n ↔ ∀ p : P n, ((e I).val p).1 + ((e I).val p).2 = E p := by
    constructor
    · intro h p; rw [← vals, h]
    · intro h; apply Nat.eq_of_factorization_eq (pos _) hn; intro q
      by_cases m : q ∈ n.primeFactors
      · exact (vals I ⟨q, m⟩).trans (h ⟨q, m⟩)
      · rw [off I q m]
        exact
          (Finsupp.notMem_support_iff.mp (show q ∉ n.factorization.support from m)).symm
  let pack (v : alloc n) : raw n := ⟨fun p => (v p).val, fun p => (v p).prop.2⟩
  let b : { I : J // norm I = n } ≃ alloc n :=
    { toFun := fun I p => ⟨(e I.val).val p, (test I.val).mp I.prop p, (e I.val).prop p⟩,
      invFun := fun v =>
        ⟨e.symm (pack v),
          (test _).mpr (fun p => by rw [e.apply_symm_apply]; exact (v p).prop.1)⟩,
      left_inv := by
        intro x; apply Subtype.ext; apply e.injective
        rw [e.apply_symm_apply],
      right_inv := by
        intro v; funext p; apply Subtype.ext
        change (e (e.symm (pack v))).val p = _; rw [e.apply_symm_apply] }
  exact ⟨b, fun _ _ => rfl⟩

open Classical in
private lemma totals {n : ℕ} (hn : n ≠ 0) (b : All n ≃ Fin 2 × alloc n)
    (hb : ∀ x, primitive x ↔ good (b x).2) :
    Nat.card (All n) = 2 * ∏ p : P n, localCount (split p.val) (E p) ∧
      Nat.card { x : All n // primitive x } =
        2 * ∏ p : P n, (if split p.val then 2 else 0) := by
  classical
  have ep (p : P n) : 0 < E p :=
    (Nat.prime_of_mem_primeFactors p.prop).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors p.prop)
  let e :
    { x : Fin 2 × alloc n // good x.2 } ≃
      Fin 2 × ((p : P n) → { v : choice (split p.val) (E p) // clean v }) :=
    { toFun := fun x => (x.val.1, fun p => ⟨x.val.2 p, x.prop p⟩),
      invFun := fun x => ⟨(x.1, fun p => (x.2 p).val), fun p => (x.2 p).prop⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  constructor
  · rw [Nat.card_congr b, Nat.card_prod, Nat.card_fin, Nat.card_pi]
    simp only [placeCount]
  · rw [Nat.card_congr ((b.subtypeEquiv hb).trans e), Nat.card_prod, Nat.card_fin,
      Nat.card_pi]
    simp only [fun p : P n => primitiveCount (split p.val) (E p) (ep p)]

private lemma select {n : ℕ} (cp : n.Coprime 84) (i : Fin 4) (pred : All n → Prop) :
    Nat.card { v : Rep n i // pred ⟨i, v⟩ } =
      if (n : ZMod 84) ∈ cell i then Nat.card { x : All n // pred x } else 0 := by
  classical
  split_ifs with hi
  · have eq (x : All n) : x.1 = i := separate _ _ _ (cells _ _ cp _ _ x.2.prop) hi
    let e : { v : Rep n i // pred ⟨i, v⟩ } ≃ { x : All n // pred x } :=
      { toFun := fun v => ⟨⟨i, v.val⟩, v.prop⟩,
        invFun := fun x => by
          obtain ⟨⟨j, v⟩, h⟩ := x; obtain rfl : j = i := eq ⟨j, v⟩
          exact ⟨v, h⟩,
        left_inv := fun _ => rfl,
        right_inv := by
          rintro ⟨⟨j, v⟩, h⟩; obtain rfl : j = i := eq ⟨j, v⟩; rfl }
    exact Nat.card_congr e
  · have no : IsEmpty { v : Rep n i // pred ⟨i, v⟩ } :=
      ⟨fun v => hi (cells _ _ cp _ _ v.val.prop)⟩
    exact Nat.card_of_isEmpty

open Classical in
/-- **The representation vector at discriminant minus eighty-four.** For a positive
integer coprime to 84, count ordered signed pairs in the four reduced forms,
with coefficient triples $(1,0,21),(2,2,11),(3,0,7),(5,4,5)$. The respective
unit residue cells are $1,25,37$; $11,23,71$; $19,31,55$; and $5,17,41$.
Outside its cell a form has no representations. Within its cell an inert prime
with odd exponent makes the count zero; otherwise the count is twice the
product of the split-prime exponents plus one, multiplying one factor per
prime. Primitive representations require all prime divisors to split, and then
there are two choices per prime, as well as the overall sign.

Use the proper-form and ideal correspondence for the four reduced classes:
over all four forms the signed pairs correspond to a unit and an integral
ideal of norm the given integer. The units are the two signs. Use unique
prime-ideal factorization away from the discriminant: above a split prime there are two prime
ideals, whose exponents add up to the exponent of the prime in the norm, while above an inert prime
there is one prime ideal, of norm the square of the prime; primitiveness means that at least one
exponent above each prime is zero. Each form is unchanged by an improper integral substitution, so
its inverse proper class equals its own. The residue cells and both multiplicities follow without
assuming a table of representation numbers.

Source: Pete L. Clark, [*Geometry of Numbers with Applications to Number Theory*](http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf#page=84),
§15.4, Theorems 15.10–15.13 and the idoneal list, pp. 82–86 (not read; unverified). The four
all-index formulas are deductions for the parameter twenty-one. -/
public theorem minus_eighty_four_full_representation_vector (K : Type) [Field K]
    [NumberField K] (n : ℕ) (hn : 0 < n) (cp : n.Coprime 84) :
    let P := ↥n.primeFactors
    let split (p : P) := IsSquare (-21 : ZMod p.val)
    let q (i : Fin 4) (x y : ℤ) :=
      (![x ^ 2 + 21 * y ^ 2, 2 * x ^ 2 + 2 * x * y + 11 * y ^ 2, 3 * x ^ 2 + 7 * y ^ 2,
            5 * x ^ 2 + 4 * x * y + 5 * y ^ 2] :
          Fin 4 → ℤ)
        i
    let Rep (i : Fin 4) := { z : ℤ × ℤ // q i z.1 z.2 = n }
    let cell : Fin 4 → Finset (ZMod 84) :=
      ![{ 1, 25, 37 }, { 11, 23, 71 }, { 19, 31, 55 }, { 5, 17, 41 }]
    (∀ i : Fin 4,
        ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
          M.det = -1 ∧
            ∀ x y : ℤ, q i (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = q i x y) ∧
      Nat.card { u : ℤ × ℤ // q 0 u.1 u.2 = 1 } = 2 ∧
        (let J := { I : Ideal (𝓞 K) // ∃ m : ℕ, ((n : 𝓞 K) ^ m) ∈ I }
        let N (I : J) := Ideal.absNorm I.val
        ∀ (e : J ≃ { v : P → ℕ × ℕ // ∀ p, ¬split p → (v p).1 = (v p).2 })
          (r : (Σ i, Rep i) ≃ Fin 2 × { I : J // N I = n }),
          (∀ I : J, N I ≠ 0) →
            (∀ (I : J) (p : P),
                (N I).factorization p.val = ((e I).val p).1 + ((e I).val p).2) →
              (∀ (I : J) (p : ℕ), p ∉ n.primeFactors → (N I).factorization p = 0) →
                (∀ x : (Σ i : Fin 4, Rep i),
                    IsCoprime x.2.val.1 x.2.val.2 ↔
                      ∀ p,
                        ((e (r x).2.val).val p).1 = 0 ∨ ((e (r x).2.val).val p).2 = 0) →
                  ∀ i : Fin 4,
                    Nat.card (Rep i) =
                        (if (n : ZMod 84) ∈ cell i then
                          2 *
                            ∏ p : P,
                              (if split p then n.factorization p.val + 1
                              else if Even (n.factorization p.val) then 1 else 0)
                        else 0) ∧
                      Nat.card { z : Rep i // IsCoprime z.val.1 z.val.2 } =
                        (if (n : ZMod 84) ∈ cell i then
                          2 * ∏ p : P, (if split p then 2 else 0)
                        else 0)) := by
  classical
  intro P split q R T; refine ⟨squareOrders.1, squareOrders.2, ?_⟩
  intro J N e r pos vals off prim i; obtain ⟨b, hb⟩ := localize N e hn.ne' pos vals off
  let combined := r.trans (Equiv.prodCongr (Equiv.refl (Fin 2)) b)
  have pred (x : All n) : primitive x ↔ good (combined x).2 := by
    change _ ↔ ∀ p, clean (b (r x).2 p); simp only [clean, hb]; exact prim x
  obtain ⟨v, u⟩ := totals hn.ne' combined pred; have full := select cp i (fun _ => True)
  have trivialCard (X : Type) : Nat.card { x : X // True } = Nat.card X :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
  rw [trivialCard, trivialCard] at full
  change _ ∧ Nat.card { x : MinusEightyFour.Rep n i // primitive ⟨i, x⟩ } = _
  exact
    ⟨by
      simpa only [v, localCount, T, P, R, q, split, cell, Rep, form,
        MinusEightyFour.split, E] using full,
      by
      simpa only [u, T, P, R, q, split, cell, Rep, form, MinusEightyFour.split, E] using
        select cp i primitive⟩


end MinusEightyFour
