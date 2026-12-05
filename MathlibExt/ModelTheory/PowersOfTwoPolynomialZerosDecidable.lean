/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Computability.RE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Pi
import Init.Data.List.MinMaxOn
import Mathlib.Tactic.Ring

/-!
# Zeros of integer polynomials at powers of two

An exponent of an evaluated monomial is a natural linear form. A large gap in a
vanishing sum of signed powers of two separates it into two vanishing sums.
Thus it suffices to preserve the small differences of the linear forms. A
finite bound for natural solutions of integer linear equations then gives a
finite search on the original polynomial encoding.
-/

namespace MathlibExt.ModelTheory.PowersOfTwoPolynomialZerosDecidableAIMLogicProblem121Wanted

@[expose] public section

/-!
Source: AIM workshop Extensions of Hilbert's tenth problem, problem list moderated by B. Poonen and
T. Scanlon, notes by J. Demeyer, Question 8 (T. Pheidas),
https://aimath.org/WWN/hilberts10th/hilberts10th.pdf. UnsolvedMath record UM-20002345
(`AIM-LOGIC-0121`), dataset ulamai/UnsolvedMath v1.8.0.

Inputs are polynomials with integer coefficients in finitely many variables, encoded as lists of
monomials (an integer coefficient and the exponents of `x₀, x₁, …`), the encoding of
`OpenConjectures.Computability.AnalyticSolutionsDecidability`. The unknowns `n₀, n₁, …` are natural
numbers; variables not occurring in `P` are irrelevant. Decidable is Mathlib's `ComputablePred` on
the encodings.
-/

/-- A polynomial `P ∈ ℤ[x₀, x₁, …]` encoded as a list of monomials, each given by its integer
coefficient and the list of exponents of `x₀, x₁, …` (missing exponents are `0`). -/
abbrev IntPolynomial := List (ℤ × List ℕ)

/-- The value `P(2^{n₀}, 2^{n₁}, …)` of the encoded polynomial `P`. -/
def evalAtPowersOfTwo (P : IntPolynomial) (n : ℕ → ℕ) : ℤ :=
  (P.map fun m => m.1 * ((m.2.zipIdx).map fun ej => ((2 : ℤ) ^ n ej.2) ^ ej.1).prod).sum

/-- `P(2^{n₀}, 2^{n₁}, …) = 0` for some natural numbers `n₀, n₁, …`. -/
def HasZeroAtPowersOfTwo (P : IntPolynomial) : Prop :=
  ∃ n : ℕ → ℕ, evalAtPowersOfTwo P n = 0

/-- AIM Extensions of Hilbert's tenth problem, Question 8 (Pheidas), as a claim: it is decidable,
given `P ∈ ℤ[x₁, …, x_m]`, whether `P(2^{n₁}, …, 2^{n_m}) = 0` for some `n₁, …, n_m ∈ ℕ`. -/
def powersOfTwoZerosDecidable : Prop :=
  ComputablePred HasZeroAtPowersOfTwo

/-- Search for a zero with the first `k` coordinates less than `b`, where `k` is the sum of
all monomial arities. The search enumerates assignments as the base-`b` digits of natural
numbers less than `b ^ k`. -/
def hasZeroAtPowersOfTwoBelow (P : IntPolynomial) (b : ℕ) : Bool :=
  Nat.anyLTTR (b ^ (P.map fun m => m.2.length).sum) fun k _ =>
    decide (evalAtPowersOfTwo P (fun j => k / b ^ j % b) = 0)

end

open scoped BigOperators

private def arity (P : IntPolynomial) : ℕ :=
  (P.map fun m => m.2.length).sum

private def monomialExponent (a : List ℕ) (n : ℕ → ℕ) : ℕ :=
  ((List.range a.length).map fun j => a.getD j 0 * n j).sum

private theorem prod_map_two_pow (l : List ℕ) :
    (l.map fun k => (2 : ℤ) ^ k).prod = (2 : ℤ) ^ l.sum := by
  induction l with
  | nil => simp
  | cons k l ih => simp [ih, pow_add]

private theorem monomialProduct_eq_power (a : List ℕ) (n : ℕ → ℕ) :
    (a.zipIdx.map fun ej => ((2 : ℤ) ^ n ej.2) ^ ej.1).prod =
      (2 : ℤ) ^ monomialExponent a n := by
  rw [monomialExponent, ← prod_map_two_pow, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  have h : j < a.length := by simpa using h₁
  simp [List.getElem_zipIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    ← pow_mul, Nat.mul_comm]

private theorem eval_eq_sum (P : IntPolynomial) (n : ℕ → ℕ) :
    evalAtPowersOfTwo P n =
      (P.map fun m => m.1 * (2 : ℤ) ^ monomialExponent m.2 n).sum := by
  simp only [evalAtPowersOfTwo, monomialProduct_eq_power]

private theorem arity_le (P : IntPolynomial) {m : ℤ × List ℕ} (hm : m ∈ P) :
    m.2.length ≤ arity P :=
  List.le_sum_of_mem (List.mem_map_of_mem hm)

private theorem eval_congr_below (P : IntPolynomial) {n n' : ℕ → ℕ}
    (h : ∀ j < arity P, n j = n' j) :
    evalAtPowersOfTwo P n = evalAtPowersOfTwo P n' := by
  simp only [eval_eq_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  congr 2
  unfold monomialExponent
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [h j ((List.mem_range.mp hj).trans_le (arity_le P hm))]

private theorem radix_covers {b : ℕ} (hb : 0 < b) (N : ℕ) (x : ℕ → ℕ)
    (hx : ∀ j < N, x j < b) :
    ∃ k < b ^ N, ∀ j < N, k / b ^ j % b = x j := by
  induction N generalizing x with
  | zero => exact ⟨0, by simp, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ N ih =>
    obtain ⟨k, hk, he⟩ := ih (fun j => x (j + 1)) (fun j hj => hx _ (Nat.succ_lt_succ hj))
    have h0 := hx 0 (Nat.zero_lt_succ N)
    refine ⟨x 0 + b * k, ?_, ?_⟩
    · calc
        x 0 + b * k < b * (k + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ b ^ (N + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left b (Nat.succ_le_of_lt hk)
    · intro j hj
      cases j with
      | zero => simp [Nat.mod_eq_of_lt h0]
      | succ j =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt h0, Nat.zero_add]
        exact he j (Nat.lt_of_succ_lt_succ hj)

private theorem boundedSearch_complete (P : IntPolynomial) {b : ℕ} (hb : 0 < b)
    {n : ℕ → ℕ} (hn : ∀ j < arity P, n j < b) (hz : evalAtPowersOfTwo P n = 0) :
    hasZeroAtPowersOfTwoBelow P b = true := by
  obtain ⟨k, hk, h⟩ := radix_covers hb (arity P) n hn
  exact Nat.anyLTTR_eq_true.mpr
    ⟨k, hk, decide_eq_true (by rwa [eval_congr_below P h])⟩

private theorem boundedSearch_sound (P : IntPolynomial) (b : ℕ)
    (h : hasZeroAtPowersOfTwoBelow P b = true) : HasZeroAtPowersOfTwo P := by
  obtain ⟨k, _, hk⟩ := Nat.anyLTTR_eq_true.mp h
  exact ⟨fun j => k / b ^ j % b, of_decide_eq_true hk⟩

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem encode_int_ofNat (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := rfl

private theorem encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

-- Use the parity of the pinned integer encoding to extract either coefficient mass.
private def coefficientMass (negative : Bool) (c : ℤ) : ℕ :=
  if negative then (-c).toNat else c.toNat

private theorem primrec_coefficientMass (negative : Bool) :
    Primrec (coefficientMass negative) := by
  have hmod := Primrec.nat_mod.comp (Primrec.encode (α := ℤ)) (Primrec.const 2)
  have hdiv := Primrec.nat_div.comp (Primrec.encode (α := ℤ)) (Primrec.const 2)
  cases negative
  · refine (Primrec.cond (Primrec.beq.comp hmod (Primrec.const 0)) hdiv
      (Primrec.const 0)).of_eq ?_
    intro c
    cases c with
    | ofNat n =>
      have hm : 2 * n % 2 = 0 := by omega
      have hd : 2 * n / 2 = n := by omega
      simp [encode_int_ofNat, coefficientMass, hm, hd]
    | negSucc n =>
      have hm : (2 * n + 1) % 2 = 1 := by omega
      simp [encode_int_negSucc, coefficientMass, hm]
  · refine (Primrec.cond (Primrec.beq.comp hmod (Primrec.const 1))
      (Primrec.succ.comp hdiv) (Primrec.const 0)).of_eq ?_
    intro c
    cases c with
    | ofNat n =>
      have hm : 2 * n % 2 = 0 := by omega
      simp [encode_int_ofNat, coefficientMass, hm]
    | negSucc n =>
      have hm : (2 * n + 1) % 2 = 1 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      simp [encode_int_negSucc, coefficientMass, hm, hd, Nat.succ_eq_add_one]

private def weightSum (negative : Bool) (P : IntPolynomial) (n : ℕ → ℕ) : ℕ :=
  (P.map fun m => coefficientMass negative m.1 * 2 ^ monomialExponent m.2 n).sum

private theorem weightSum_sub (P : IntPolynomial) (n : ℕ → ℕ) :
    (weightSum false P n : ℤ) - (weightSum true P n : ℤ) = evalAtPowersOfTwo P n := by
  induction P with
  | nil => simp [weightSum, evalAtPowersOfTwo]
  | cons m P ih =>
    have hc : (coefficientMass false m.1 : ℤ) - (coefficientMass true m.1 : ℤ) = m.1 :=
      Int.toNat_sub_toNat_neg m.1
    have hcons (negative : Bool) : weightSum negative (m :: P) n =
        coefficientMass negative m.1 * 2 ^ monomialExponent m.2 n + weightSum negative P n :=
      rfl
    rw [hcons, hcons, eval_eq_sum (m :: P), List.map_cons, List.sum_cons, ← eval_eq_sum P n, ← ih]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    calc
      _ = ((coefficientMass false m.1 : ℤ) - (coefficientMass true m.1 : ℤ)) *
            (2 : ℤ) ^ monomialExponent m.2 n +
          ((weightSum false P n : ℤ) - (weightSum true P n : ℤ)) := by ring
      _ = _ := by rw [hc]

private theorem primrec_eval_zero :
    Primrec (fun a : IntPolynomial × ℕ × ℕ =>
      decide (evalAtPowersOfTwo a.1 (fun j => a.2.2 / a.2.1 ^ j % a.2.1) = 0)) := by
  let exponent (a : List ℕ × ℕ × ℕ) :=
    monomialExponent a.1 (fun j => a.2.2 / a.2.1 ^ j % a.2.1)
  have he : Primrec exponent := by
    unfold exponent monomialExponent
    exact Primrec.list_sum <| Primrec.list_map (Primrec.list_range.comp
      (Primrec.list_length.comp Primrec.fst)) <| Primrec.nat_mul.comp₂
      (Primrec.list_getD 0 |>.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (Primrec.nat_mod.comp₂
        (Primrec.nat_div.comp₂ (Primrec.snd.comp₂ (Primrec.snd.comp₂ Primrec₂.left))
          (primrec_pow.comp₂ (Primrec.fst.comp₂ (Primrec.snd.comp₂ Primrec₂.left)) Primrec₂.right))
        (Primrec.fst.comp₂ (Primrec.snd.comp₂ Primrec₂.left)))
  have hw (negative : Bool) : Primrec (fun a : IntPolynomial × ℕ × ℕ =>
      weightSum negative a.1 (fun j => a.2.2 / a.2.1 ^ j % a.2.1)) := by
    unfold weightSum
    exact Primrec.list_sum <| Primrec.list_map Primrec.fst <| Primrec.nat_mul.comp₂
      ((primrec_coefficientMass negative).comp₂ (Primrec.fst.comp₂ Primrec₂.right))
      (primrec_pow.comp₂ (Primrec.const 2).to₂ <| he.comp₂
        (Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
          (Primrec.snd.comp₂ Primrec₂.left)))
  have hp := (Primrec.eq.comp (hw false) (hw true)).decide
  refine hp.of_eq fun a => ?_
  simp only [decide_eq_decide]
  rw [← weightSum_sub, sub_eq_zero, Int.natCast_inj]

private theorem primrec_arity : Primrec arity := by
  unfold arity
  exact Primrec.list_sum <| Primrec.list_map Primrec.id <|
    Primrec.list_length.comp₂ (Primrec.snd.comp₂ Primrec₂.right)

private theorem primrec_searchTest : Primrec₂ (fun (a : IntPolynomial × ℕ) k ↦
    decide (evalAtPowersOfTwo a.1 (fun j ↦ k / a.2 ^ j % a.2) = 0)) := by
  have harg : Primrec (fun a : (IntPolynomial × ℕ) × ℕ ↦ (a.1.1, a.1.2, a.2)) :=
    (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact (primrec_eval_zero.comp harg).to₂

private theorem boundedSearch_eq_list (P : IntPolynomial) (b : ℕ) :
    (List.range (b ^ arity P)).any (fun k ↦
      decide (evalAtPowersOfTwo P (fun j ↦ k / b ^ j % b) = 0)) =
    hasZeroAtPowersOfTwoBelow P b := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, hasZeroAtPowersOfTwoBelow, Nat.anyLTTR_eq_true]
  simp only [arity, List.mem_range, exists_prop]

private theorem primrec_boundedSearch : Primrec₂ hasZeroAtPowersOfTwoBelow := by
  have hrange : Primrec (fun a : IntPolynomial × ℕ ↦ List.range (a.2 ^ arity a.1)) :=
    Primrec.list_range.comp (primrec_pow.comp Primrec.snd (primrec_arity.comp Primrec.fst))
  exact (Primrec.of_eq (Primrec.list_any hrange primrec_searchTest)
    (fun a ↦ boundedSearch_eq_list a.1 a.2)).to₂

/-! ### Preservation across gaps in a signed power sum -/

namespace ClosePowerSums

private def weightedSum {α : Type} (xs : List α) (c : α → ℤ) (e : α → ℕ) : ℤ :=
  (xs.map fun i => c i * (2 : ℤ) ^ e i).sum

private def coefficientMass {α : Type} (xs : List α) (c : α → ℤ) : ℕ :=
  (xs.map fun i => (c i).natAbs).sum

private theorem weightedSum_factor {α : Type} (xs : List α) (c : α → ℤ) (e : α → ℕ)
    (k : ℕ) (hk : ∀ i ∈ xs, k ≤ e i) :
    weightedSum xs c e = (2 : ℤ) ^ k * weightedSum xs c (fun i => e i - k) := by
  induction xs with
  | nil => simp [weightedSum]
  | cons a xs ih =>
    have ha := hk a (List.mem_cons_self)
    have ht : ∀ i ∈ xs, k ≤ e i := fun i hi => hk i (List.mem_cons_of_mem _ hi)
    have he : k + (e a - k) = e a := by omega
    have hp : (2 : ℤ) ^ e a = (2 : ℤ) ^ k * (2 : ℤ) ^ (e a - k) := by
      rw [← Int.pow_add, he]
    unfold weightedSum at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih ht, hp, Int.mul_add]
    rw [Int.mul_left_comm (c a)]

private theorem natAbs_weightedSum_le {α : Type} (xs : List α) (c : α → ℤ) (e : α → ℕ)
    (k : ℕ) (hk : ∀ i ∈ xs, e i ≤ k) :
    (weightedSum xs c e).natAbs ≤ coefficientMass xs c * (2 : ℕ) ^ k := by
  induction xs with
  | nil => simp [weightedSum, coefficientMass]
  | cons a xs ih =>
    simp only [weightedSum, coefficientMass, List.map_cons, List.sum_cons, Nat.add_mul]
    refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ?_)
    · rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hk a (List.mem_cons_self)))
    · exact ih fun i hi => hk i (List.mem_cons_of_mem _ hi)

private theorem sum_filter_le {α : Type} (xs : List α) (p : α → Bool) (w : α → ℕ) :
    ((xs.filter p).map w).sum ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem sum_filter_compl {α : Type} (xs : List α) (p : α → Bool) (w : α → ℤ) :
    (xs.map w).sum = ((xs.filter p).map w).sum + ((xs.filter fun i => !p i).map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem zeroSumOfConstantShift {α : Type} (xs : List α) (c : α → ℤ) (e f : α → ℕ)
    (a : α) (hmin : ∀ i ∈ xs, e a ≤ e i)
    (hs : ∀ i ∈ xs, (f i : ℤ) - e i = (f a : ℤ) - e a)
    (hz : weightedSum xs c e = 0) : weightedSum xs c f = 0 := by
  have hfmin (i : α) (hi : i ∈ xs) : f a ≤ f i := by
    have hei := hmin i hi
    have hsi := hs i hi
    omega
  have hrelative : weightedSum xs c (fun i => f i - f a) =
      weightedSum xs c (fun i => e i - e a) := by
    unfold weightedSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hei := hmin i hi
    have hfi := hfmin i hi
    have hsi := hs i hi
    have heq : f i - f a = e i - e a := by omega
    simp only [heq]
  rw [weightedSum_factor xs c e (e a) hmin] at hz
  have hzero := (Int.mul_eq_zero.mp hz).resolve_left (Int.pow_ne_zero (by decide))
  rw [weightedSum_factor xs c f (f a) hfmin, hrelative, hzero, Int.mul_zero]

-- A radius of G suffices; using it keeps the hypothesis unchanged under filtering.
private theorem zeroSumOfLocalDifferences {α : Type} (xs : List α) (c : α → ℤ) (e f : α → ℕ)
    (G : ℕ) (hG : coefficientMass xs c ≤ G)
    (hd : ∀ i ∈ xs, ∀ j ∈ xs, e i ≤ e j → e j - e i ≤ G →
      (f j : ℤ) - f i = (e j : ℤ) - e i)
    (hz : weightedSum xs c e = 0) : weightedSum xs c f = 0 := by
  classical
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases hne : xs = []
    · simp [hne, weightedSum]
    let a := xs.minOn e hne
    have ha : a ∈ xs := List.minOn_mem
    have hmin (i : α) (hi : i ∈ xs) : e a ≤ e i := List.apply_minOn_le_of_mem hi
    let shift (i : α) : ℤ := (f i : ℤ) - e i
    by_cases hs : ∀ i ∈ xs, shift i = shift a
    · exact zeroSumOfConstantShift xs c e f a hmin hs hz
    -- Cut at the least exponent whose shift differs from the shift at the minimum.
    let bad := xs.filter fun i => decide (shift i ≠ shift a)
    have hbad : bad ≠ [] := by
      intro hempty
      apply hs
      intro i hi
      by_cases heq : shift i = shift a
      · exact heq
      · have hibad : i ∈ bad := by simp [bad, hi, heq]
        rw [hempty] at hibad
        exact (List.not_mem_nil hibad).elim
    let b := bad.minOn e hbad
    have hbbad : b ∈ bad := List.minOn_mem
    have hbInfo : b ∈ xs ∧ shift b ≠ shift a := by simpa [bad] using hbbad
    obtain ⟨hb, hbshift⟩ := hbInfo
    have hgap (i : α) (hi : i ∈ xs) (hsi : shift i = shift a) (hib : e i ≤ e b) :
        G < e b - e i := by
      apply Nat.lt_of_not_ge
      intro hclose
      have hdiff := hd i hi b hb hib hclose
      apply hbshift
      dsimp [shift] at hsi ⊢
      omega
    have hagap := hgap a ha rfl (hmin b hb)
    have hab : e a < e b := by omega
    have hGb : G ≤ e b := by omega
    let p (i : α) := decide (e i < e b)
    let low := xs.filter p
    let high := xs.filter (fun i => !p i)
    have hlo (i : α) (hi : i ∈ low) : i ∈ xs ∧ e i < e b := by
      simpa [low, p] using hi
    have hhi (i : α) (hi : i ∈ high) : i ∈ xs ∧ e b ≤ e i := by
      simpa [high, p] using hi
    have hlowShift (i : α) (hi : i ∈ low) : shift i = shift a := by
      obtain ⟨hix, hiex⟩ := hlo i hi
      by_cases heq : shift i = shift a
      · exact heq
      · have hibad : i ∈ bad := by simp [bad, hix, heq]
        have hbi : e b ≤ e i := List.apply_minOn_le_of_mem hibad
        exact (Nat.not_le_of_lt hiex hbi).elim
    let k := e b - G
    have hlowBound (i : α) (hi : i ∈ low) : e i ≤ k := by
      obtain ⟨hix, hiex⟩ := hlo i hi
      have h := hgap i hix (hlowShift i hi) (Nat.le_of_lt hiex)
      dsimp [k]
      omega
    have hsplit (u : α → ℕ) :
        weightedSum xs c u = weightedSum low c u + weightedSum high c u :=
      sum_filter_compl xs p _
    have hsum := hz
    rw [hsplit e] at hsum
    have hlowNeg : weightedSum low c e = -(weightedSum high c e) := by omega
    -- The high sum is a multiple of 2^e(b); the low sum is too, but is smaller in magnitude.
    have hdiv : (2 : ℕ) ^ e b ∣ (weightedSum low c e).natAbs := by
      rw [hlowNeg, weightedSum_factor high c e (e b) (fun i hi => (hhi i hi).2)]
      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.dvd_mul_right _ _
    have hmassLow : coefficientMass low c ≤ G :=
      Nat.le_trans (sum_filter_le xs p _) hG
    have hsmall : (weightedSum low c e).natAbs < (2 : ℕ) ^ e b := calc
      _ ≤ coefficientMass low c * (2 : ℕ) ^ k := natAbs_weightedSum_le low c e k hlowBound
      _ ≤ G * (2 : ℕ) ^ k := Nat.mul_le_mul_right _ hmassLow
      _ < (2 : ℕ) ^ G * (2 : ℕ) ^ k :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos k)
      _ = _ := by
        have hk : G + k = e b := by dsimp [k]; omega
        rw [← Nat.pow_add, hk]
    have hlowZero : weightedSum low c e = 0 := by
      by_cases hzLow : weightedSum low c e = 0
      · exact hzLow
      · have hpos := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hzLow)
        exact (Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdiv) hsmall).elim
    have hhighZero : weightedSum high c e = 0 := by omega
    have hhighLen : high.length < xs.length := by
      apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
      intro heq
      have hahigh := (List.length_filter_eq_length_iff.mp heq) a ha
      simp [p, hab] at hahigh
    have hmassHigh : coefficientMass high c ≤ G :=
      Nat.le_trans (sum_filter_le xs (fun i => !p i) _) hG
    have hdHigh (i : α) (hi : i ∈ high) (j : α) (hj : j ∈ high)
        (hij : e i ≤ e j) (hdist : e j - e i ≤ G) :
        (f j : ℤ) - f i = (e j : ℤ) - e i :=
      hd i (hhi i hi).1 j (hhi j hj).1 hij hdist
    have hhighF : weightedSum high c f = 0 := by
      exact ih high.length (hlen ▸ hhighLen) high hmassHigh hdHigh hhighZero rfl
    have hlowF : weightedSum low c f = 0 :=
      zeroSumOfConstantShift low c e f a (fun i hi => hmin i (hlo i hi).1) hlowShift hlowZero
    rw [hsplit f, hlowF, hhighF, Int.zero_add]

end ClosePowerSums

/-! ### A finite bound for natural solutions of linear equations -/

private theorem smallLinearSolution {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℤ) (b : ι → ℤ) (B : ℕ)
    (hA : ∀ i, ∑ j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (h : ∃ x : κ → ℕ, ∀ i, ∑ j, A i j * (x j : ℤ) = b i) :
    ∃ x : κ → ℕ, (∀ i, ∑ j, A i j * (x j : ℤ) = b i) ∧
      ∀ j, x j < 2 ^ ((2 * B + 1) ^ Fintype.card ι) := by
  classical
  let row (v : κ → ℕ) (i : ι) : ℤ := ∑ j, A i j * (v j : ℤ)
  let solves (v : κ → ℕ) : Prop := ∀ i, row v i = b i
  let cost (v : κ → ℕ) : ℕ := ∑ j, v j
  have hex : ∃ n, ∃ v, solves v ∧ cost v = n := by
    obtain ⟨v, hv⟩ := h
    exact ⟨cost v, v, hv, rfl⟩
  obtain ⟨x, hx, hcost⟩ := Nat.find_spec hex
  refine ⟨x, hx, ?_⟩
  let S := (2 * B + 1) ^ Fintype.card ι
  let quot (k : ℕ) (j : κ) : ℕ := x j / 2 ^ k
  let bit (k : ℕ) (j : κ) : ℕ := quot k j % 2
  let residual (k : ℕ) (i : ι) : ℤ := row (quot k) i
  have row_splice (u v : κ → ℕ) (d : ℕ) (i : ι) :
      row (fun j => u j + d * v j) i = row u i + (d : ℤ) * row v i := by
    dsimp only [row]
    simp only [Int.natCast_add, Int.natCast_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  have quot_succ (k : ℕ) (j : κ) : quot k j / 2 = quot (k + 1) j := by
    change x j / 2 ^ k / 2 = x j / 2 ^ (k + 1)
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have bit_bound (k : ℕ) (i : ι) : (row (bit k) i).natAbs ≤ B := by
    calc
      (row (bit k) i).natAbs ≤ ∑ j, (A i j * (bit k j : ℤ)).natAbs :=
        Finset.le_sum_of_subadditive Int.natAbs (by decide) Int.natAbs_add_le
          Finset.univ _
      _ ≤ ∑ j, (A i j).natAbs := by
        apply Finset.sum_le_sum
        intro j _
        have hj : bit k j ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
        simpa only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_one] using
          Nat.mul_le_mul_left (A i j).natAbs hj
      _ ≤ B := hA i
  -- Dividing off one bit replaces the residual by half its difference from the bit row.
  have residual_bound (k : ℕ) (i : ι) : (residual k i).natAbs ≤ B := by
    induction k with
    | zero =>
        have hzero : quot 0 = x := by
          funext j
          simp [quot]
        simpa only [residual, hzero, hx i] using hb i
    | succ k ih =>
        have hsplit : (fun j => bit k j + 2 * quot (k + 1) j) = quot k := by
          funext j
          rw [← quot_succ k j]
          exact Nat.mod_add_div (quot k j) 2
        have hstep : residual k i = row (bit k) i + 2 * residual (k + 1) i := by
          simpa only [hsplit, Int.cast_ofNat_Int] using
            (row_splice (bit k) (quot (k + 1)) 2 i)
        have hdiff : (2 : ℤ) * residual (k + 1) i = residual k i - row (bit k) i := by
          omega
        have hab := Int.natAbs_sub_le (residual k i) (row (bit k) i)
        rw [← hdiff, Int.natAbs_mul] at hab
        change 2 * (residual (k + 1) i).natAbs ≤ _ at hab
        have hbit := bit_bound k i
        omega
  -- Offset each signed residual coordinate to encode it in Fin (2 * B + 1).
  have shift_bounds (k : ℕ) (i : ι) :
      0 ≤ (B : ℤ) + residual k i ∧ (B : ℤ) + residual k i ≤ (2 * B : ℕ) := by
    have hab : ((residual k i).natAbs : ℤ) ≤ B := Int.ofNat_le.mpr (residual_bound k i)
    have hu : residual k i ≤ ((residual k i).natAbs : ℤ) := Int.le_natAbs
    have hl : -(residual k i) ≤ ((residual k i).natAbs : ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(residual k i)))
    omega
  let encode (k : Fin (S + 1)) (i : ι) : Fin (2 * B + 1) :=
    ⟨((B : ℤ) + residual k i).toNat, by
      obtain ⟨hl, hu⟩ := shift_bounds k i
      omega⟩
  have hcard : Fintype.card (ι → Fin (2 * B + 1)) < Fintype.card (Fin (S + 1)) := by
    simp [Fintype.card_pi, Finset.prod_const, S]
  have hcollision : ∃ p q : Fin (S + 1), p ≠ q ∧ encode p = encode q := by
    by_contra hn
    apply Fintype.not_injective_of_card_lt encode hcard
    intro p q hpq
    by_contra hne
    exact hn ⟨p, q, hne, hpq⟩
  have hordered : ∃ p q : Fin (S + 1), p < q ∧ encode p = encode q := by
    obtain ⟨p, q, hne, heq⟩ := hcollision
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · exact ⟨p, q, hpq, heq⟩
    · exact ⟨q, p, hqp, heq.symm⟩
  obtain ⟨p, q, hpq, heq⟩ := hordered
  have hres_eq (i : ι) : residual p i = residual q i := by
    have he := congrArg (fun f : ι → Fin (2 * B + 1) => ((f i).val : ℤ)) heq
    change (((B : ℤ) + residual p i).toNat : ℤ) =
      (((B : ℤ) + residual q i).toNat : ℤ) at he
    rw [Int.toNat_of_nonneg (shift_bounds p i).1, Int.toNat_of_nonneg (shift_bounds q i).1] at he
    exact add_left_cancel he
  -- Retain the lower p bits and replace the upper part at p by the upper part at q.
  let low (j : κ) : ℕ := x j % 2 ^ (p : ℕ)
  let y (j : κ) : ℕ := low j + 2 ^ (p : ℕ) * quot q j
  have low_split (j : κ) : low j + 2 ^ (p : ℕ) * quot p j = x j :=
    Nat.mod_add_div _ _
  have hy : solves y := by
    intro i
    calc
      row y i = row low i + ((2 ^ (p : ℕ) : ℕ) : ℤ) * residual q i := row_splice _ _ _ _
      _ = row (fun j => low j + 2 ^ (p : ℕ) * quot p j) i := by
        rw [hres_eq i |>.symm]
        exact (row_splice _ _ _ _).symm
      _ = row x i := congrArg (fun v => row v i) (funext low_split)
      _ = b i := hx i
  have quot_anti {a c : ℕ} (hac : a ≤ c) (j : κ) : quot c j ≤ quot a j :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hac) (Nat.two_pow_pos a)
  have hpq' : (p : ℕ) < (q : ℕ) := hpq
  have hy_le (j : κ) : y j ≤ x j := by
    calc
      y j ≤ low j + 2 ^ (p : ℕ) * quot p j :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (quot_anti hpq'.le j)) _
      _ = x j := low_split j
  intro j
  change x j < 2 ^ S
  by_contra hn
  have hj : 2 ^ S ≤ x j := Nat.le_of_not_gt hn
  have hpS : (p : ℕ) ≤ S := Nat.le_of_lt_succ p.isLt
  have hpos : 0 < quot p j := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
    simpa only [Nat.one_mul] using Nat.le_trans
      (Nat.pow_le_pow_right Nat.zero_lt_two hpS) hj
  have hquot_lt : quot q j < quot p j := by
    calc
      quot q j ≤ quot ((p : ℕ) + 1) j := quot_anti (Nat.succ_le_of_lt hpq') j
      _ = quot p j / 2 := (quot_succ _ _).symm
      _ < quot p j := Nat.div_lt_self hpos (by decide)
  have hy_lt : y j < x j := by
    calc
      y j < low j + 2 ^ (p : ℕ) * quot p j :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hquot_lt (Nat.two_pow_pos _)) _
      _ = x j := low_split j
  have hsum : cost y < cost x :=
    Finset.sum_lt_sum (fun j _ => hy_le j) ⟨j, Finset.mem_univ j, hy_lt⟩
  exact (Nat.find_min hex (hsum.trans_eq hcost)) ⟨y, hy, rfl⟩

/-! ### The finite search bound for the polynomial -/

private def absoluteMass (P : IntPolynomial) : ℕ :=
  (P.map fun m => m.1.natAbs).sum

private def exponentMass (P : IntPolynomial) : ℕ :=
  (P.map fun m => m.2.sum).sum

private def residualBound (P : IntPolynomial) : ℕ :=
  2 * exponentMass P + absoluteMass P

private def exponentBound (P : IntPolynomial) : ℕ :=
  2 ^ ((2 * residualBound P + 1) ^ (P.length * P.length))

private theorem sum_range_list (N : ℕ) (g : ℕ → ℕ) :
    ((List.range N).map g).sum = ∑ j : Fin N, g j := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp

private theorem sum_getD_mul (a : List ℕ) (N : ℕ) (h : a.length ≤ N) (n : ℕ → ℕ) :
    ∑ j : Fin N, a.getD j.val 0 * n j.val = monomialExponent a n := by
  rw [monomialExponent, sum_range_list,
    Fin.sum_univ_eq_sum_range (fun j ↦ a.getD j 0 * n j) N,
    Fin.sum_univ_eq_sum_range (fun j ↦ a.getD j 0 * n j) a.length]
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro j _ hj
  have hj' : a.length ≤ j := Nat.le_of_not_gt (fun h' => hj (Finset.mem_range.mpr h'))
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj']

private theorem sum_getD (a : List ℕ) (N : ℕ) (h : a.length ≤ N) :
    ∑ j : Fin N, a.getD j.val 0 = a.sum := by
  simpa only [Nat.mul_one] using (sum_getD_mul a N h fun _ => 1).trans (by
    unfold monomialExponent
    congr 1
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂])

private theorem primrec_exponentBound : Primrec exponentBound := by
  have habs : Primrec Int.natAbs :=
    (Primrec.nat_add.comp (primrec_coefficientMass false) (primrec_coefficientMass true)).of_eq
      fun c => by simpa only [coefficientMass, Bool.false_eq_true, ite_false, ite_true] using
        Int.toNat_add_toNat_neg_eq_natAbs c
  have hmass : Primrec absoluteMass :=
    Primrec.list_sum (Primrec.list_map Primrec.id (habs.comp₂ (Primrec.fst.comp₂ Primrec₂.right)))
  have hdegree : Primrec exponentMass :=
    Primrec.list_sum (Primrec.list_map Primrec.id
      ((Primrec.list_sum Primrec.snd).comp₂ Primrec₂.right))
  have hbound : Primrec residualBound :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hdegree) hmass
  exact primrec_pow.comp (Primrec.const 2) <| primrec_pow.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hbound))
    (Primrec.nat_mul.comp Primrec.list_length Primrec.list_length)

private theorem smallRoot (P : IntPolynomial) (h : HasZeroAtPowersOfTwo P) :
    ∃ n : ℕ → ℕ, (∀ j < arity P, n j < exponentBound P) ∧ evalAtPowersOfTwo P n = 0 := by
  classical
  obtain ⟨n, hn⟩ := h
  let c (i : Fin P.length) := P[i.val].1
  let e (v : ℕ → ℕ) (i : Fin P.length) := monomialExponent P[i.val].2 v
  let a (i : Fin P.length) (j : Fin (arity P)) := (P[i.val].2.getD j.val 0 : ℤ)
  have hArity (i : Fin P.length) : P[i.val].2.length ≤ arity P :=
    arity_le P (List.getElem_mem i.isLt)
  have hE (v : ℕ → ℕ) (i : Fin P.length) :
      (e v i : ℤ) = ∑ j : Fin (arity P), a i j * (v j : ℤ) := by
    simp only [e, ← sum_getD_mul _ _ (hArity i) v, Nat.cast_sum, Nat.cast_mul, a]
  -- Only the observed short, nonnegative differences need to be preserved.
  -- Other rows are zero equations so the size of the system is fixed by `P`.
  let close (p : Fin P.length × Fin P.length) :=
    e n p.1 ≤ e n p.2 ∧ e n p.2 - e n p.1 ≤ absoluteMass P
  let A (p : Fin P.length × Fin P.length) (j : Fin (arity P)) : ℤ :=
    if close p then a p.2 j - a p.1 j else 0
  let b (p : Fin P.length × Fin P.length) : ℤ :=
    if close p then (e n p.2 : ℤ) - e n p.1 else 0
  have hrow (v : ℕ → ℕ) (p : Fin P.length × Fin P.length) :
      ∑ j : Fin (arity P), (a p.2 j - a p.1 j) * (v j : ℤ) =
        (e v p.2 : ℤ) - e v p.1 := by
    simp only [sub_mul, Finset.sum_sub_distrib, hE]
  have hdegree (i : Fin P.length) :
      ∑ j : Fin (arity P), (a i j).natAbs ≤ exponentMass P := by
    simpa only [a, Int.natAbs_natCast, sum_getD _ _ (hArity i)] using
      (show P[i.val].2.sum ≤ exponentMass P from
        List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i.isLt)))
  have hA (p : Fin P.length × Fin P.length) :
      ∑ j : Fin (arity P), (A p j).natAbs ≤ residualBound P := by
    by_cases hp : close p
    · simp only [A, ite_eq_left hp]
      calc
        _ ≤ ∑ j : Fin (arity P), ((a p.2 j).natAbs + (a p.1 j).natAbs) :=
          Finset.sum_le_sum fun j _ => Int.natAbs_sub_le _ _
        _ ≤ residualBound P := by
          rw [Finset.sum_add_distrib]
          have h₁ := hdegree p.1
          have h₂ := hdegree p.2
          unfold residualBound
          omega
    · simp [A, hp]
  have hb (p : Fin P.length × Fin P.length) : (b p).natAbs ≤ residualBound P := by
    by_cases hp : close p
    · unfold b
      rw [ite_eq_left hp, ← Int.natCast_sub hp.1, Int.natAbs_natCast]
      exact hp.2.trans (Nat.le_add_left _ _)
    · simp [b, hp]
  have hsolution : ∃ x : Fin (arity P) → ℕ, ∀ p, ∑ j, A p j * (x j : ℤ) = b p := by
    refine ⟨fun j => n j, fun p => ?_⟩
    by_cases hp : close p
    · simpa only [A, b, ite_eq_left hp] using hrow n p
    · simp [A, b, hp]
  obtain ⟨x, hx, hxBound⟩ := smallLinearSolution A b (residualBound P) hA hb hsolution
  let v (j : ℕ) := if hj : j < arity P then x ⟨j, hj⟩ else 0
  have hv (j : Fin (arity P)) : v j = x j := dite_eq_left j.isLt
  have hvBound (j : ℕ) (hj : j < arity P) : v j < exponentBound P := by
    simpa only [v, dite_eq_left hj, exponentBound, Fintype.card_prod, Fintype.card_fin] using
      hxBound ⟨j, hj⟩
  have hdiff (i j : Fin P.length) (hp : close (i, j)) :
      (e v j : ℤ) - e v i = (e n j : ℤ) - e n i := by
    rw [← hrow v (i, j)]
    simpa only [A, b, ite_eq_left hp, hv] using hx (i, j)
  let xs := List.ofFn (fun i : Fin P.length => i)
  have hmass : (xs.map fun i => (c i).natAbs).sum = absoluteMass P := by
    simp only [xs, c, absoluteMass, List.map_ofFn, Function.comp_def]
    exact congrArg List.sum (List.ofFn_getElem_eq_map P (fun m ↦ m.1.natAbs))
  have heval (w : ℕ → ℕ) :
      evalAtPowersOfTwo P w = (xs.map fun i => c i * (2 : ℤ) ^ e w i).sum := by
    simp only [eval_eq_sum, xs, c, e, List.map_ofFn, Function.comp_def]
    exact congrArg List.sum (List.ofFn_getElem_eq_map P
      (fun m ↦ m.1 * (2 : ℤ) ^ monomialExponent m.2 w)).symm
  refine ⟨v, hvBound, ?_⟩
  rw [heval]
  exact ClosePowerSums.zeroSumOfLocalDifferences xs c (e n) (e v) (absoluteMass P) hmass.le
    (fun i _ j _ hij hnear ↦ hdiff i j ⟨hij, hnear⟩) ((heval n).symm.trans hn)

/--
Resolved true: the workshop's problem list answers Pheidas's question: it is decidable whether an
integer polynomial vanishes at some point `(2^{n₁}, …, 2^{n_m})`, a fact related to the Mordell-Lang
conjecture for tori. Source: AIM workshop Extensions of Hilbert's tenth problem, problem list
moderated by B. Poonen and T. Scanlon, notes by J. Demeyer, Question 8 (T. Pheidas),
https://aimath.org/WWN/hilberts10th/hilberts10th.pdf; resolution: AIM workshop Extensions of
Hilbert's tenth problem, problem list (B. Poonen, T. Scanlon, J. Demeyer), answer recorded under
Question 8, Question 8: 'The answer is YES: this is related to the Mordell-Lang conjecture for
tori.', https://aimath.org/WWN/hilberts10th/hilberts10th.pdf.
-/
public theorem powersOfTwoZerosDecidable_holds : powersOfTwoZerosDecidable := by
  let check (P : IntPolynomial) := hasZeroAtPowersOfTwoBelow P (exponentBound P)
  have hcheck : Primrec check := primrec_boundedSearch.comp Primrec.id primrec_exponentBound
  refine ComputablePred.computable_iff.mpr ⟨check, hcheck.to_comp, ?_⟩
  funext P
  apply propext
  constructor
  · intro h
    obtain ⟨n, hn, hz⟩ := smallRoot P h
    exact boundedSearch_complete P (Nat.two_pow_pos _) hn hz
  · exact boundedSearch_sound P _

end MathlibExt.ModelTheory.PowersOfTwoPolynomialZerosDecidableAIMLogicProblem121Wanted
