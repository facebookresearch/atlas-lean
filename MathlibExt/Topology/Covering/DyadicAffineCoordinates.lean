/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BaumslagSolitarGenerators
public import Mathlib.Data.Dyadic.Basic
public import Mathlib.Tactic

/-! # Dyadic affine coordinates for the circle-doubling group -/
public noncomputable section
open Set Function MetaMathlibExt
namespace DoublingCircle
/-- The Baumslag–Solitar group `BaumslagSolitar 1 2`. -/
abbrev BS :=
  BaumslagSolitar 1 2

/-- The first generator `BaumslagSolitar.of 1 2 0` of `BS`. -/
abbrev a : BS :=
  BaumslagSolitar.of 1 2 0

/-- The second generator `BaumslagSolitar.of 1 2 1` of `BS`. -/
abbrev b : BS :=
  BaumslagSolitar.of 1 2 1

/-- The dyadic number $2^j$. -/
def unit (j : ℤ) :=
  Dyadic.ofIntWithPrec 1 (-j)

/-- The dyadic number $2^j z$. -/
@[expose]
def form (j z : ℤ) :=
  unit j * (z : Dyadic)

lemma rat_unit (j : ℤ) : (unit j).toRat = (2 : ℚ) ^ j := by
  rw [unit, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; simp

lemma rat_form (j z : ℤ) : (form j z).toRat = (2 : ℚ) ^ j * z := by
  rw [form, Dyadic.toRat_mul, rat_unit, Dyadic.toRat_intCast]

lemma unit_zero : unit 0 = 1 :=
  Dyadic.toRat_inj.mp (by rw [rat_unit, zpow_zero, Dyadic.toRat_one])

lemma unit_one : unit 1 = 2 :=
  Dyadic.toRat_inj.mp (by rw [rat_unit, zpow_one]; decide)

lemma unit_add (i j : ℤ) : unit (i + j) = unit i * unit j :=
  Dyadic.toRat_inj.mp
    (by
      rw [rat_unit, Dyadic.toRat_mul, rat_unit, rat_unit,
        zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)])

lemma form_inj (j : ℤ) : Injective (form j) := by
  intro z w eq
  have h := congrArg Dyadic.toRat eq; rw [rat_form, rat_form] at h
  exact_mod_cast (mul_left_cancel₀ (zpow_ne_zero j (by norm_num : (2 : ℚ) ≠ 0)) h)

lemma form_add (j z w : ℤ) : form j (z + w) = form j z + form j w := by
  simp [form, mul_add]

lemma form_neg (j z : ℤ) : form j (-z) = -form j z := by simp [form]

lemma form_down (j : ℤ) (n : ℕ) (z : ℤ) : form (j + n) z = form j ((2 : ℤ) ^ n * z) := by
  apply Dyadic.toRat_inj.mp
  rw [rat_form, rat_form, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
  push_cast; ring

lemma unit_form (k j z : ℤ) : unit k * form j z = form (k + j) z := by
  rw [form, form, unit_add, mul_assoc]

lemma exists_form (q : Dyadic) : ∃ j z : ℤ, q = form j z := by
  cases q with
  | zero => exact ⟨0, 0, by simp [form]⟩
  | ofOdd n k hn =>
    exact
      ⟨-k, n,
        Dyadic.toRat_inj.mp
          (by rw [Dyadic.toRat_ofOdd_eq_mul_two_pow, rat_form, mul_comm])⟩

/-- The integer $2^{\max(j-k,0)}z$. -/
def down (j k z : ℤ) :=
  (2 : ℤ) ^ (j - k).toNat * z

lemma down_form {k j : ℤ} (h : k ≤ j) (z : ℤ) : form j z = form k (down j k z) := by
  have eq : k + ((j - k).toNat : ℤ) = j := by omega
  exact (congrArg (form · z) eq).symm.trans (form_down k _ z)

lemma common_form (p q : Dyadic) : ∃ j z w : ℤ, p = form j z ∧ q = form j w := by
  obtain ⟨j, z, rfl⟩ := exists_form p; obtain ⟨k, w, rfl⟩ := exists_form q
  exact ⟨min j k, _, _, down_form (min_le_left ..) _, down_form (min_le_right ..) _⟩

/-- A dyadic offset and an integer level. The group law below composes them as the affine maps
$x\mapsto\mathrm{offset}+2^{\mathrm{level}}x$. -/
structure Aff where
  offset : Dyadic
  level : ℤ
  deriving DecidableEq

@[ext]
lemma Aff.extensional {g h : Aff} (e : g.offset = h.offset) (f : g.level = h.level) : g = h := by
  cases g; cases h; congr

/-- The group law $(q,j)(r,k)=(q+2^jr,\,j+k)$, with identity $(0,0)$ and
inverse $(-2^{-j}q,\,-j)$. -/
instance affineGroup : Group Aff where
  one := ⟨0, 0⟩
  mul g h := ⟨g.offset + unit g.level * h.offset, g.level + h.level⟩
  inv g := ⟨-unit (-g.level) * g.offset, -g.level⟩
  mul_assoc g h k := by
    apply Aff.extensional
    · change (g.offset + unit g.level * h.offset) + unit (g.level + h.level) * k.offset =
        g.offset + unit g.level * (h.offset + unit h.level * k.offset)
      rw [unit_add]; ring
    · exact add_assoc g.level h.level k.level
  one_mul g := by
    apply Aff.extensional
    · change 0 + unit 0 * g.offset = g.offset; rw [unit_zero, one_mul, zero_add]
    · exact zero_add g.level
  mul_one g := by
    apply Aff.extensional
    · change g.offset + unit g.level * 0 = g.offset; rw [mul_zero, add_zero]
    · exact add_zero g.level
  inv_mul_cancel g := by
    apply Aff.extensional
    · change -unit (-g.level) * g.offset + unit (-g.level) * g.offset = 0; ring
    · exact neg_add_cancel g.level

lemma one_coords : (1 : Aff).offset = 0 ∧ (1 : Aff).level = 0 :=
  ⟨rfl, rfl⟩

lemma mul_offset (g h : Aff) : (g * h).offset = g.offset + unit g.level * h.offset := rfl

lemma mul_level (g h : Aff) : (g * h).level = g.level + h.level := rfl

/-- The element with offset $q$ and level $0$. -/
@[expose]
def trans (q : Dyadic) : Aff :=
  ⟨q, 0⟩

/-- The element with offset $0$ and level $j$. -/
@[expose]
def rise (j : ℤ) : Aff :=
  ⟨0, j⟩

private def translations : Multiplicative Dyadic →* Aff where
  toFun q := trans q.toAdd
  map_one' := rfl
  map_mul' p q := by
    apply Aff.extensional
    · change p.toAdd + q.toAdd = p.toAdd + unit 0 * q.toAdd; rw [unit_zero, one_mul]
    · rfl

private def rises : Multiplicative ℤ →* Aff where
  toFun j := rise j.toAdd
  map_one' := rfl
  map_mul' i j := by
    apply Aff.extensional
    · change 0 = 0 + unit i.toAdd * 0; rw [mul_zero, add_zero]
    · rfl

lemma trans_add (q r : Dyadic) : trans (q + r) = trans q * trans r :=
  translations.map_mul (Multiplicative.ofAdd q) (Multiplicative.ofAdd r)

lemma rise_add (i j : ℤ) : rise (i + j) = rise i * rise j :=
  rises.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)

lemma rise_conj (k : ℤ) (q : Dyadic) :
    rise k * trans q * (rise k)⁻¹ = trans (unit k * q) := by
  apply Aff.extensional
  · change 0 + unit k * q + unit (k + 0) * (-unit (-k) * 0) = unit k * q; ring
  · change k + 0 + -k = 0; omega

private lemma target_rel : rise 1 * trans 1 ^ (1 : ℕ) * (rise 1)⁻¹ = trans 1 ^ (2 : ℕ) :=
  by rw [pow_one, rise_conj, unit_one, mul_one, pow_two, ← trans_add]; norm_num

/-- The homomorphism from `BS` to `Aff` sending `a` to `trans 1` and `b` to `rise 1`. -/
def toAff : BS →* Aff :=
  (BaumslagSolitar.existsUnique_hom (m := 1) (n := 2) (x := trans 1) (y := rise 1)
      target_rel).choose

lemma toAff_a : toAff a = trans 1 :=
  (BaumslagSolitar.existsUnique_hom (m := 1) (n := 2) target_rel).choose_spec.1.1

lemma toAff_b : toAff b = rise 1 :=
  (BaumslagSolitar.existsUnique_hom (m := 1) (n := 2) target_rel).choose_spec.1.2

-- A translation by 2^j z is conjugation of a^z by b^j. Refining the denominator
-- does not change this element of the given presentation.
private def slice (j z : ℤ) : BS :=
  (MulAut.conj (b ^ j)) (a ^ z)

private lemma slice_add (j z w : ℤ) : slice j (z + w) = slice j z * slice j w := by
  unfold slice; rw [zpow_add, map_mul]

private lemma slice_step (j z : ℤ) : slice (j + 1) z = slice j (2 * z) := by
  have e : b * a * b⁻¹ = a ^ 2 := by simpa using BaumslagSolitar.conj_pow 1 2
  have eq : MulAut.conj b (a ^ z) = (a ^ 2) ^ z := by
    rw [map_zpow]
    exact congrArg (· ^ z) e
  unfold slice; rw [zpow_add_one, map_mul, MulAut.mul_apply, eq, zpow_mul]; rfl

private lemma slice_down (j : ℤ) (n : ℕ) (z : ℤ) :
    slice (j + n) z = slice j ((2 : ℤ) ^ n * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => push_cast; rw [← add_assoc, slice_step, ih, pow_succ, mul_assoc]

private lemma down_slice {k j : ℤ} (h : k ≤ j) (z : ℤ) :
    slice j z = slice k (down j k z) := by
  have eq : k + ((j - k).toNat : ℤ) = j := by omega
  exact (congrArg (slice · z) eq).symm.trans (slice_down k _ z)

private lemma slice_eq {j k z w : ℤ} (e : form j z = form k w) : slice j z = slice k w := by
  let l := min j k; have h : l ≤ j := min_le_left ..
  have h' : l ≤ k := min_le_right ..; rw [down_form h, down_form h'] at e
  rw [down_slice h, down_slice h', (form_inj l e)]

private def writeQ (q : Dyadic) :=
  slice (exists_form q).choose (exists_form q).choose_spec.choose

private lemma write_form (j z : ℤ) : writeQ (form j z) = slice j z :=
  slice_eq (exists_form _).choose_spec.choose_spec.symm

private lemma write_add (q r : Dyadic) : writeQ (q + r) = writeQ q * writeQ r := by
  obtain ⟨j, z, w, rfl, rfl⟩ := common_form q r
  rw [← form_add, write_form, write_form, write_form, slice_add]

private lemma conjugate_write (k : ℤ) (q : Dyadic) :
    b ^ k * writeQ q * (b ^ k)⁻¹ = writeQ (unit k * q) := by
  obtain ⟨j, z, rfl⟩ := exists_form q
  rw [unit_form, write_form, write_form, slice, slice, zpow_add, map_mul,
    MulAut.mul_apply]
  rfl

private def fromAff : Aff →* BS where
  toFun g := writeQ g.offset * b ^ g.level
  map_one' := by
    change writeQ 0 * b ^ (0 : ℤ) = 1
    rw [show (0 : Dyadic) = form 0 0 by simp [form], write_form]; simp [slice]
  map_mul' g
    h := by
    change writeQ (g.offset + unit g.level * h.offset) * b ^ (g.level + h.level) = _
    rw [write_add, ← conjugate_write, zpow_add]; group

private lemma from_a : fromAff (trans 1) = a := by
  change writeQ 1 * b ^ (0 : ℤ) = _
  rw [show (1 : Dyadic) = form 0 1 by simp [form, unit_zero], write_form]; simp [slice]

private lemma from_b : fromAff (rise 1) = b := by
  change writeQ 0 * b ^ (1 : ℤ) = _
  rw [show (0 : Dyadic) = form 0 0 by simp [form], write_form]; simp [slice]

private lemma rise_pow (j : ℤ) : rise 1 ^ j = rise j := by
  change rises (Multiplicative.ofAdd 1) ^ j = rises _; rw [← map_zpow]
  apply congrArg rises; apply Multiplicative.toAdd.injective; change j • (1 : ℤ) = j
  simp

private lemma trans_pow (z : ℤ) : trans 1 ^ z = trans (z : Dyadic) := by
  change translations (Multiplicative.ofAdd 1) ^ z = translations _; rw [← map_zpow]
  apply congrArg translations; apply Multiplicative.toAdd.injective
  change z • (1 : Dyadic) = (z : Dyadic); simp

private lemma to_write (q : Dyadic) : toAff (writeQ q) = trans q := by
  obtain ⟨j, z, rfl⟩ := exists_form q
  rw [write_form, slice, MulAut.conj_apply, map_mul, map_mul, map_inv, map_zpow,
    map_zpow, toAff_a, toAff_b, rise_pow, trans_pow, rise_conj]
  rfl

/-- **The circle-doubling group has dyadic affine coordinates.**

The presented group $\mathrm{BS}(1,2)=\langle a,b\mid bab^{-1}=a^2\rangle$ is isomorphic to
the group of pairs $(q,k)$ with $q\in\mathbb Z[1/2]$ and $k\in\mathbb Z$, with multiplication
$(q,k)(r,j)=(q+2^k r,k+j)$.

Source: Derived here for the computation posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.B, Exercise 5, printed p. 96. -/
def coordinates : BS ≃* Aff := by
  have e : fromAff.comp toAff = MonoidHom.id BS := by
    apply PresentedGroup.ext; intro i; fin_cases i
    · exact (congrArg fromAff toAff_a).trans from_a
    · exact (congrArg fromAff toAff_b).trans from_b
  have f : RightInverse fromAff toAff := by
    intro g
    change toAff (writeQ g.offset * b ^ g.level) = g
    rw [map_mul, to_write, map_zpow, toAff_b, rise_pow]; apply Aff.extensional
    · change g.offset + unit 0 * 0 = g.offset; rw [mul_zero, add_zero]
    · exact zero_add _
  exact
    { toAff with invFun := fromAff, left_inv := DFunLike.congr_fun e, right_inv := f }

lemma generators : coordinates a = trans 1 ∧ coordinates b = rise 1 :=
  ⟨toAff_a, toAff_b⟩

end DoublingCircle
