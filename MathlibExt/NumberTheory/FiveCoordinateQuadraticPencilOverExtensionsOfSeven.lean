/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FiniteFieldRepresentationNumbers
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A diagonal pencil of five squares over finite extensions of the field of seven elements
-/

namespace SevenQuadraticPencil
open Finset
private instance sevenPencilPrime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private abbrev V (F : Type*) :=
  Fin 5 → F

private def a {F : Type*} [Field F] (v : V F) : F :=
  ∑ i, v i ^ 2

private def b {F : Type*} [Field F] (v : V F) : F :=
  ∑ i, (i.val : F) * v i ^ 2

private def qf {F : Type*} [Field F] (t : F) (v : V F) : F :=
  ∑ i, ((i.val : F) - t) * v i ^ 2

private noncomputable abbrev zeros {F X : Type*} [Zero F] (f : X → F) : ℤ :=
  Nat.card { x : X // f x = 0 }

private lemma pencil {F : Type*} [Field F] (t : F) (v : V F) : qf t v = b v - t * a v :=
  by dsimp [qf, b, a]; simp only [mul_sum, sub_mul, sum_sub_distrib]

private lemma charNe (F : Type*) [Field F] [CharP F 7] : ringChar F ≠ 2 := by
  rw [ringChar.eq F 7]; decide

private def scalar (F : Type*) [Field F] [CharP F 7] : ZMod 7 →+* F :=
  ZMod.castHom (dvd_refl 7) F

private lemma distinct (F : Type*) [Field F] [CharP F 7] :
    Function.Injective (fun i : Fin 5 => (i.val : F)) := by
  intro i j h
  have eq : (scalar F (i.val : ZMod 7)) = scalar F (j.val : ZMod 7) := by
    simpa only [map_natCast] using h
  exact
    (by decide : Function.Injective (fun t : Fin 5 => (t.val : ZMod 7)))
      ((scalar F).injective eq)

private lemma ordinary (F : Type*) [Field F] [Fintype F] [CharP F 7] (t : F)
    (h : ∀ i : Fin 5, (i.val : F) ≠ t) : zeros (qf t) = (Fintype.card F : ℤ) ^ 4 := by
  classical
  let w (i : Fin 5) : Fˣ := Units.mk0 ((i.val : F) - t) (sub_ne_zero.mpr (h i))
  have e := (FiniteField.diagonal_representation_numbers (F := F) (charNe F) 2).1 w 0
  simpa only [qf, zeros, w, Units.val_mk0, mul_zero, quadraticChar_zero, add_zero] using e

private lemma infinity (F : Type*) [Field F] [Fintype F] [CharP F 7] :
    zeros (a (F := F)) = (Fintype.card F : ℤ) ^ 4 := by
  classical
  have e :=
    (FiniteField.diagonal_representation_numbers (F := F) (charNe F) 2).1 (fun _ => 1) 0
  simpa only [zeros, a, Units.val_one, one_mul, mul_zero, quadraticChar_zero,
    add_zero] using e

private def det7 (i : Fin 5) : ZMod 7 :=
  ∏ j : Fin 4, (((i.succAbove j).val : ZMod 7) - (i.val : ZMod 7))

private lemma sextic (F : Type*) [Field F] [CharP F 7] (r : ℕ) :
    (3 : F) ^ (7 ^ r / 2) = (-1 : F) ^ r := by
  have three : (3 : F) ^ 3 = -1 := by
    have e := congrArg (scalar F) (by decide : (3 : ZMod 7) ^ 3 = -1)
    simpa only [map_ofNat, map_pow, map_neg, map_one] using e
  have parity (r : ℕ) : 7 ^ r % 2 = 1 := by
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
  induction r with
  | zero => simp
  | succ r
    ih =>
    have e : 7 ^ (r + 1) / 2 = (7 ^ r / 2) * 7 + 3 := by
      have h := parity r
      rw [pow_succ]; omega
    rw [e, pow_add, pow_mul, ih, three, ← pow_mul, show r * 7 = r + 2 * (3 * r) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_succ]

private lemma charThree (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 7]
    (r : ℕ) (card : Fintype.card F = 7 ^ r) :
    quadraticChar F 3 = if Even r then 1 else -1 := by
  classical
  have nz : (3 : F) ≠ 0 := by
    have e : scalar F (3 : ZMod 7) ≠ scalar F 0 := (scalar F).injective.ne (by decide)
    simpa only [map_ofNat, map_zero] using e
  have neg : (-1 : F) ≠ 1 := by
    have e : scalar F (-1 : ZMod 7) ≠ scalar F 1 := (scalar F).injective.ne (by decide)
    simpa only [map_neg, map_one] using e
  rw [quadraticChar_eq_pow_of_char_ne_two (charNe F) nz, card, sextic]
  rcases Nat.even_or_odd r with ev | od
  · rw [ev.neg_one_pow, ite_eq_left rfl, ite_eq_left ev]
  · rw [od.neg_one_pow, ite_eq_right neg, ite_eq_right (Nat.not_even_iff_odd.mpr od)]

private noncomputable def dropOne (F : Type*) [Field F] (i : Fin 5) :
    let t : F := i.val
    let Q (v : Fin 4 → F) := ∑ j, (((i.succAbove j).val : F) - t) * v j ^ 2
    { v : V F // qf t v = 0 } ≃ F × { v : Fin 4 → F // Q v = 0 } := by
  intro t Q
  have proj (v : V F) : qf t v = Q (fun j => v (i.succAbove j)) := by
    unfold qf
    rw [Fin.sum_univ_succAbove _ i]; simp [Q, t]
  exact
    {
      toFun := fun v =>
        (v.val i, ⟨fun j => v.val (i.succAbove j), (proj v.val).symm.trans v.prop⟩),
      invFun := fun v => ⟨i.insertNth v.1 v.2.val, by rw [proj]; simpa using v.2.prop⟩,
      left_inv := by intro x; apply Subtype.ext; exact Fin.insertNth_self_removeNth ..,
      right_inv := by
        rintro ⟨x, y⟩; apply Prod.ext
        · change Fin.insertNth (α := fun _ : Fin 5 => F) i x y.val i = x
          exact Fin.insertNth_apply_same (α := fun _ : Fin 5 => F) i x y.val
        · apply Subtype.ext; funext j
          change Fin.insertNth (α := fun _ : Fin 5 => F) i x y.val (i.succAbove j) = y.val j
          simp }

private lemma singular (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 7]
    (i : Fin 5) :
    zeros (qf (i.val : F)) =
      (Fintype.card F : ℤ) ^ 4 +
        (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) *
          quadraticChar F ((scalar F) (det7 i)) := by
  classical
  let w (j : Fin 4) : Fˣ :=
    Units.mk0 (((i.succAbove j).val : F) - i.val)
      (sub_ne_zero.mpr fun h => Fin.succAbove_ne i j ((distinct F) h))
  have c := (FiniteField.diagonal_representation_numbers (F := F) (charNe F) 1).2 w 0
  have det : (∏ j : Fin 4, (w j : F)) = (scalar F) (det7 i) := by simp [det7, w, map_prod]
  have e := Nat.card_congr (dropOne F i)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := F)] at e
  change ((Nat.card { v : V F // qf (i.val : F) v = 0 } : ℕ) : ℤ) = _
  rw [e, Nat.cast_mul]
  simp only [Units.val_mk0, w, show (1 + 1 : ℕ) = 2 from rfl, neg_one_sq, one_mul,
    ite_true] at c
  rw [show quadraticChar F (scalar F (det7 i)) = quadraticChar F (∏ j : Fin 4, (w j : F))
      from congrArg _ det.symm]
  dsimp [w] at *; rw [c]; ring

private abbrev common {F : Type*} [Field F] (v : V F) : Prop :=
  a v = 0 ∧ b v = 0

private abbrev affine (F : Type*) [Field F] :=
  { v : V F // common v }

private lemma indicator {F X : Type*} [Field F] [Fintype X] [DecidableEq F] (f : X → F) :
    zeros f = ∑ x : X, if f x = 0 then (1 : ℤ) else 0 := by
  rw [zeros, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp

private lemma incidence (F : Type*) [Field F] [Fintype F] :
    zeros (a (F := F)) + ∑ t : F, zeros (qf t) =
      (Fintype.card F : ℤ) ^ 5 + (Fintype.card F : ℤ) * Nat.card (affine F) := by
  classical
  let q : ℤ := Fintype.card F
  have atv (v : V F) :
    (if a v = 0 then (1 : ℤ) else 0) + (∑ t : F, if qf t v = 0 then (1 : ℤ) else 0) =
      1 + q * (if common v then 1 else 0) := by
    simp_rw [pencil]; by_cases av : a v = 0
    · by_cases bv : b v = 0 <;> simp [common, av, bv, q, add_comm]
    · have eq (t : F) : b v - t * a v = 0 ↔ t = b v / a v := by
        rw [sub_eq_zero, eq_div_iff av, eq_comm]
      simp only [eq, common, av, ite_false, false_and, zero_add, mul_zero, add_zero]; simp
  rw [indicator]; simp_rw [indicator (qf _)]; rw [sum_comm, ← sum_add_distrib]
  simp_rw [atv]; rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  congr 1; change q * (∑ x : V F, if common x then (1 : ℤ) else 0) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [q]

private lemma contribution (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 7]
    (r : ℕ) (card : Fintype.card F = 7 ^ r) :
    (∑ i : Fin 5, quadraticChar F (scalar F (det7 i))) = if Even r then 5 else 1 := by
  have det (i : Fin 5) : det7 i = (![3, 1, 4, 1, 3] : Fin 5 → ZMod 7) i :=
    (by decide : ∀ i : Fin 5, det7 i = (![3, 1, 4, 1, 3] : Fin 5 → ZMod 7) i) i
  have nz : (2 : F) ≠ 0 := by
    have e : scalar F (2 : ZMod 7) ≠ scalar F 0 := (scalar F).injective.ne (by decide)
    simpa only [map_ofNat, map_zero] using e
  have four : quadraticChar F 4 = 1 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact quadraticChar_sq_one' nz
  simp only [det, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    map_ofNat, map_one, four, charThree F r card]
  split_ifs <;> norm_num

private lemma affineCount (F : Type*) [Field F] [Fintype F] [CharP F 7]
    (r : ℕ) (card : Fintype.card F = 7 ^ r) :
    let q : ℤ := Fintype.card F
    (Nat.card (affine F) : ℤ) = q ^ 3 + (if Even r then 5 else 1) * q * (q - 1) := by
  classical
  intro q
  let ext (i : Fin 5) : ℤ := q ^ 2 * (q - 1) * quadraticChar F (scalar F (det7 i))
  have compare (t : F) :
    zeros (qf t) = q ^ 4 + ∑ i : Fin 5, if (i.val : F) = t then ext i else 0 := by
    by_cases ex : ∃ i : Fin 5, (i.val : F) = t
    · obtain ⟨i, rfl⟩ := ex
      rw [sum_eq_single i (fun j _ ne => ite_eq_right fun e => ne (distinct F e))
          (fun no => (no (mem_univ i)).elim),
        ite_eq_left rfl]
      exact singular F i
    · push Not at ex; simpa [ex] using ordinary F t ex
  have all := incidence F; simp_rw [compare] at all
  rw [infinity, sum_add_distrib, sum_comm] at all
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul] at all
  change q ^ 4 + (q * q ^ 4 + ∑ i : Fin 5, ext i) = _ at all
  simp only [ext, ← mul_sum, contribution F r card] at all
  have pos : 0 < q := by
    change (0 : ℤ) < (Fintype.card F : ℤ)
    exact_mod_cast Fintype.card_pos (α := F)
  change
    q ^ 4 + (q * q ^ 4 + q ^ 2 * (q - 1) * (if Even r then 5 else 1)) =
      q ^ 5 + q * Nat.card (affine F) at all
  apply mul_left_cancel₀ pos.ne' (b := _) (c := _)
  linear_combination (norm := ring_nf) -all

private def normalized {F : Type*} [Field F] (v : V F) : Prop :=
  ∃ j : Fin 5, v j = 1 ∧ ∀ k < j, v k = 0

private lemma scalarZeros {F : Type*} [Field F] (c : F) (v : V F) :
    a (c • v) = c ^ 2 * a v ∧ b (c • v) = c ^ 2 * b v := by
  dsimp only [a, b, Pi.smul_apply, smul_eq_mul]; constructor
  · simp only [mul_pow, mul_sum]
  · simp only [mul_pow, mul_sum]; apply sum_congr rfl; intro i _; ring

private lemma cover (F : Type*) [Field F] :
    ∃ e : { v : V F // common v ∧ v ≠ 0 } ≃ Fˣ × { v : V F // common v ∧ normalized v },
      ∀ u, (e.symm u).val = u.1.val • u.2.val := by
  classical
  let NZ := { v : V F // common v ∧ v ≠ 0 }
  let PP := { v : V F // common v ∧ normalized v }
  let f (u : Fˣ × PP) : NZ :=
    ⟨(u.1 : F) • u.2.val,
      (by
        obtain ⟨h, k⟩ := scalarZeros u.1.val u.2.val; rw [u.2.prop.1.1, mul_zero] at h
        rw [u.2.prop.1.2, mul_zero] at k; exact ⟨h, k⟩),
      by
      obtain ⟨j, h, _⟩ := u.2.prop.2; intro eq; have z := congrFun eq j
      change u.1.val * u.2.val j = 0 at z; rw [h, mul_one] at z; exact u.1.ne_zero z⟩
  have inj : Function.Injective f := by
    rintro ⟨u, x⟩ ⟨v, y⟩ e; have eq := congrArg Subtype.val e
    change u.val • x.val = v.val • y.val at eq; obtain ⟨i, hi, hx⟩ := x.prop.2
    obtain ⟨j, hj, hy⟩ := y.prop.2
    have coord (l : Fin 5) : u.val * x.val l = v.val * y.val l := congrFun eq l
    have ij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · have a := coord i; rw [hi, hy _ h, mul_one, mul_zero] at a
        exact False.elim (u.ne_zero a)
      · exact h
      · have a := coord j; rw [hj, hx _ h, mul_one, mul_zero] at a
        exact False.elim (v.ne_zero a.symm)
    subst j; have e := coord i; rw [hi, hj, mul_one, mul_one] at e
    obtain rfl : u = v := Units.ext e
    exact
      Prod.ext rfl (Subtype.ext (funext fun l => mul_left_cancel₀ u.ne_zero (coord l)))
  have sur : Function.Surjective f := by
    rintro ⟨x, com, nz⟩; let s := univ.filter (fun i : Fin 5 => x i ≠ 0)
    have nzs : s.Nonempty := by
      by_contra! h; apply nz; funext i; by_contra bad
      exact (Finset.notMem_empty i) (h ▸ (show i ∈ s by simpa [s] using bad))
    let i := s.min' nzs; have hi : x i ≠ 0 := (mem_filter.mp (s.min'_mem nzs)).2
    let u := Units.mk0 (x i) hi; let y := u.val⁻¹ • x
    have hy : normalized y := by
      refine ⟨i, by change (x i)⁻¹ * x i = 1; rw [inv_mul_cancel₀ hi], ?_⟩; intro j lt
      have notj : j ∉ s := fun h => (not_le_of_gt lt) (s.min'_le _ h)
      have z : x j = 0 := by simpa [s] using notj
      change u.val⁻¹ * x j = 0; rw [z, mul_zero]
    have cy : common y := by
      obtain ⟨h, k⟩ := scalarZeros u.val⁻¹ x
      exact ⟨h.trans (by rw [com.1, mul_zero]), k.trans (by rw [com.2, mul_zero])⟩
    refine ⟨(u, ⟨y, cy, hy⟩), Subtype.ext ?_⟩; change u.val • (u.val⁻¹ • x) = x
    rw [← mul_smul, mul_inv_cancel₀ u.ne_zero, one_smul]
  exact ⟨(Equiv.ofBijective f ⟨inj, sur⟩).symm, fun _ => rfl⟩

private noncomputable abbrev projCount (F : Type*) [Field F] : ℤ :=
  Nat.card { v : V F // common v ∧ normalized v }

private lemma projective (F : Type*) [Field F] [Fintype F] [CharP F 7]
    (r : ℕ) (card : Fintype.card F = 7 ^ r) :
    let q : ℤ := Fintype.card F
    projCount F = q ^ 2 + ((if Even r then 5 else 1) + 1) * q + 1 := by
  classical
  intro q; obtain ⟨e, _⟩ := cover F; let S := univ.filter (common (F := F))
  have z : (0 : V F) ∈ S := by simp [S, common, a, b]
  have eq (x : V F) : (common x ∧ x ≠ 0) ↔ x ∈ S.erase 0 := by
    simp only [mem_erase, S, mem_filter, mem_univ, true_and]; tauto
  have n := Nat.card_congr (Equiv.subtypeEquivRight eq)
  rw [Nat.card_eq_fintype_card (α := ↥(S.erase 0)), Fintype.card_coe] at n
  have cardS : Nat.card (affine F) = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := Finset.card_erase_add_one z
  rw [← n, Nat.card_congr e, Nat.card_prod, Nat.card_units, ← cardS] at h
  have hZ := congrArg (fun t : ℕ => (t : ℤ)) h
  push_cast [Nat.cast_sub
        (show 1 ≤ Nat.card F by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_pos)] at hZ
  rw [Nat.card_eq_fintype_card (α := F), affineCount F r card] at hZ
  change
    (q - 1) * projCount F + 1 = q ^ 3 + (if Even r then 5 else 1) * q * (q - 1) at hZ
  have pos : 1 < q := by
    change (1 : ℤ) < (Fintype.card F : ℤ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  apply mul_left_cancel₀ (sub_ne_zero.mpr pos.ne') (a := q - 1); linear_combination hZ

/-- **Two diagonal quadrics over every finite extension of seven.** In five coordinates
indexed from zero through four, set the sum of the squares and the sum of the
squares weighted by their indices both equal to zero. Over the field of order
$q=7^r$ with $r>0$, the affine count, including the origin, is
$q^3+cq(q-1)$, where $c=1$ in odd extension degree and $c=5$ in even degree.
The projective counts are $(q+1)^2$ and $q^2+6q+1$, respectively. In the base
field there are 385 affine zeros and 64 projective points.

Count incidences with the pencil of the two equations. Its five singular
members have one free coordinate; their remaining diagonal determinants
reduce to three, one, four, one and three. The quadratic character of three
changes sign with the parity of the extension degree. All other members,
including the member at infinity, have the ordinary five-variable zero count.
For the projective count, divide nonzero vectors by their first nonzero
coordinate; each normalized point has exactly one scalar orbit of size $q-1$.

Source: Pete L. Clark, [*Fattening up Warning’s Second Theorem*](https://arxiv.org/pdf/1506.06743v1#page=2),
§1.2, Theorem 1.1 and the discussion of sharpness, p. 2. The source gives
divisibility and lower bounds; the exact counts for this pencil are deductions. -/
public theorem five_coordinate_quadratic_pencil_over_extensions_of_seven (F : Type*)
    [Field F] [Fintype F] [CharP F 7] (r : ℕ) (_positive : 0 < r)
    (card : Fintype.card F = 7 ^ r) :
    let q : ℤ := Fintype.card F
    let c : ℤ := if Even r then 5 else 1
    let Z (x : Fin 5 → F) := (∑ i, x i ^ 2) = 0 ∧ (∑ i, (i.val : F) * x i ^ 2) = 0
    let P (x : Fin 5 → F) := Z x ∧ ∃ j : Fin 5, x j = 1 ∧ ∀ k < j, x k = 0
    (Nat.card { x // Z x } : ℤ) = q ^ 3 + c * q * (q - 1) ∧
      (Nat.card { x // P x } : ℤ) = q ^ 2 + (c + 1) * q + 1 ∧
        (∃ e : { x // Z x ∧ x ≠ 0 } ≃ Fˣ × { x // P x },
            ∀ u, (e.symm u).val = u.1.val • u.2.val) ∧
          (∀ t : F,
              (∀ i : Fin 5, (i.val : F) ≠ t) →
                (Nat.card { v : Fin 5 → F // (∑ i, ((i.val : F) - t) * v i ^ 2) = 0 } :
                    ℤ) =
                  q ^ 4) ∧
            (∀ i : Fin 5,
                (∏ j : Fin 4, (((i.succAbove j).val : F) - (i.val : F))) =
                  (![3, 1, 4, 1, 3] : Fin 5 → F) i) ∧
              (r = 1 → Nat.card { x // Z x } = 385 ∧ Nat.card { x // P x } = 64) := by
  classical
  intro q c Z P; have aff := affineCount F r card; have pro := projective F r card
  refine ⟨aff, pro, cover F, ordinary F, ?_, ?_⟩
  · intro i
    have h :=
      congrArg (scalar F)
        ((by decide : ∀ i : Fin 5, det7 i = (![3, 1, 4, 1, 3] : Fin 5 → ZMod 7) i) i)
    simp only [det7, map_prod, map_sub, map_natCast] at h; rw [h]
    fin_cases i <;> simp [map_ofNat]
  · rintro rfl; change ((Nat.card { x // Z x } : ℕ) : ℤ) = _ at aff
    change ((Nat.card { x // P x } : ℕ) : ℤ) = _ at pro; rw [card] at aff pro
    norm_num at aff pro; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact ⟨by exact_mod_cast aff, by exact_mod_cast pro⟩


end SevenQuadraticPencil
