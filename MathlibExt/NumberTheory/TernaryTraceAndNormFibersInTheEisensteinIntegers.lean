/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# Ternary trace and norm fibers in the Eisenstein integers
-/

namespace EisensteinFiber
open PadicInt
private instance eisensteinTernaryPrime : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

private abbrev R :=
  ℤ_[3]

private abbrev Z (n : ℕ) :=
  ZMod (3 ^ n)

private noncomputable abbrev red (n : ℕ) : R →+* Z n :=
  PadicInt.toZModPow n

private noncomputable abbrev red3 : R →+* ZMod 3 :=
  PadicInt.toZMod

private lemma eqRed (n : ℕ) (x y : R) : red n x = red n y ↔ (3 : R) ^ n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow,
    Ideal.mem_span_singleton]
  rfl

private lemma eq3 (x y : R) : red3 x = red3 y ↔ (3 : R) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  rfl

private lemma unit3 (u : R) : red3 u ≠ 0 ↔ IsUnit u := by
  change ¬u ∈ RingHom.ker red3 ↔ _; rw [ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact not_not

private lemma resSquares (u : ZMod 3) : u ≠ 0 ∧ IsSquare u ↔ u = 1 := by
  decide +revert +kernel

private lemma vunit (u : Rˣ) : (u.val : R).valuation = 0 := by
  have e := PadicInt.valuation_mul (x := u.val) (y := u.inv) u.ne_zero (u⁻¹).ne_zero
  rw [u.val_inv, PadicInt.valuation_one] at e; omega

private lemma dvdVal (j : ℕ) {x : R} (hx : x ≠ 0) : (3 : R) ^ j ∣ x ↔ j ≤ x.valuation :=
  (Ideal.mem_span_singleton.symm.trans (PadicInt.mem_span_pow_iff_le_valuation x hx j))

private lemma pVal (j : ℕ) (y : Rˣ) : ((3 : R) ^ j * y.val).valuation = j :=
  (PadicInt.valuation_p_pow_mul j y.val y.ne_zero).trans (by rw [vunit, Nat.add_zero])

private lemma sameOrder {v w n : ℕ} (vn : v < n) (u s : Rˣ)
    (he : red n ((3 : R) ^ v * u.val) = red n (3 ^ w * s.val)) : v = w := by
  have zero (j : ℕ) (k : ℕ) (y : Rˣ) : (3 : R) ^ j ∣ 3 ^ k * y.val ↔ j ≤ k := by
    rw [dvdVal j (mul_ne_zero (pow_ne_zero _ (by norm_num)) y.ne_zero), pVal]
  have same (j : ℕ) (hj : j ≤ n) : j ≤ v ↔ j ≤ w := by
    have dv := (pow_dvd_pow (3 : R) hj).trans ((eqRed ..).mp he)
    rw [← zero j v u, ← zero j w s]
    exact ⟨fun h => (dvd_sub_right h).mp dv, fun h => (dvd_sub_left h).mp dv⟩
  have lo := (same v vn.le).mp le_rfl; have hi := (same (v + 1) vn).mpr; omega

private lemma zeroCriterion (n : ℕ) (x : R) : red n (3 * x ^ 2) = 0 ↔ red (n / 2) x = 0 := by
  by_cases xz : x = 0; · simp [xz]
  have h : 3 * x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ xz)
  rw [← map_zero (red n), eqRed, sub_zero, ← map_zero (red (n / 2)), eqRed, sub_zero,
    dvdVal _ h, dvdVal _ xz, PadicInt.valuation_mul (by norm_num) (pow_ne_zero _ xz),
    show (3 : R).valuation = 1 from PadicInt.valuation_p, PadicInt.valuation_pow]
  omega

private lemma necessary {n v : ℕ} (vn : v < n) (u : Rˣ) (x : R)
    (h : red n ((3 : R) ^ v * u.val) = red n (3 * x ^ 2)) :
    ∃ j, v = 2 * j + 1 ∧ (red3 u.val = 1) ∧ x.valuation = j := by
  have un : red n ((3 : R) ^ v * u.val) ≠ 0 := by
    intro hz
    rw [← map_zero (red n), eqRed, sub_zero,
      dvdVal _ (mul_ne_zero (pow_ne_zero _ (by norm_num)) u.ne_zero), pVal] at hz
    omega
  have xn : x ≠ 0 := by intro z; apply un; rw [h, z]; simp
  let t := unitCoeff xn; let j := x.valuation
  have sp : 3 * x ^ 2 = (3 : R) ^ (2 * j + 1) * (t ^ 2 : Rˣ).val := by
    conv_lhs => rw [unitCoeff_spec xn]
    change 3 * (t.val * 3 ^ j) ^ 2 = 3 ^ (2 * j + 1) * t.val ^ 2
    rw [pow_succ 3 (2 * j), Nat.mul_comm 2 j, pow_mul]; ring
  have ev := sameOrder vn u (t ^ 2) (h.trans (congrArg (red n) sp))
  refine ⟨j, ev, ?_, rfl⟩
  have dv := (eqRed n _ _).mp (h.trans (congrArg (red n) sp)); rw [← ev, ← mul_sub] at dv
  have dv' := (pow_dvd_pow (3 : R) vn).trans dv
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))] at dv'
  have e := (eq3 ..).mpr dv'; apply (resSquares _).mp
  exact
    ⟨(unit3 _).mpr u.isUnit,
      ⟨red3 t.val, by rw [e, Units.val_pow_eq_pow_val, map_pow, pow_two]⟩⟩

private lemma unitRoots (m : ℕ) (y : R) (r : Rˣ) :
    red m (y ^ 2) = red m (r.val ^ 2) ↔
      red m y = red m r.val ∨ red m y = red m (-r.val) := by
  constructor
  · intro eq; have dv := (eqRed m _ _).mp eq; rw [sq_sub_sq] at dv
    have good : IsUnit (y + r.val) ∨ IsUnit (y - r.val) := by
      by_contra! no; have a := not_imp_not.mpr (unit3 _).mp no.1
      have b := not_imp_not.mpr (unit3 _).mp no.2
      push Not at a b; rw [map_add] at a; rw [map_sub] at b
      have u := (unit3 _).mpr r.isUnit
      have z : (2 : ZMod 3) * red3 r.val = 0 := by linear_combination a - b
      exact (mul_ne_zero (by decide) u) z
    rcases good with g | g
    · left; apply (eqRed ..).mpr; exact g.dvd_mul_left.mp dv
    · right; apply (eqRed ..).mpr; rw [sub_neg_eq_add]; exact g.dvd_mul_right.mp dv
  · rintro (eq | eq) <;> simp only [map_pow, eq, map_neg, even_two.neg_pow]

private lemma signedBalls (j k : ℕ) (r : Rˣ) (x : R) :
    red (2 * j + k + 2) (3 * x ^ 2) = red (2 * j + k + 2) (3 ^ (2 * j + 1) * r.val ^ 2) ↔
      red (j + k + 1) x = red (j + k + 1) (3 ^ j * r.val) ∨
        red (j + k + 1) x = red (j + k + 1) (-(3 ^ j * r.val)) := by
  have eqn : 2 * j + k + 2 = (2 * j + 1) + (k + 1) := by omega
  have iff (y : R) :
    red (2 * j + k + 2) (3 * (3 ^ j * y) ^ 2) =
        red (2 * j + k + 2) (3 ^ (2 * j + 1) * r.val ^ 2) ↔
      red (k + 1) (y ^ 2) = red (k + 1) (r.val ^ 2) := by
    rw [eqRed, eqRed, eqn, pow_add,
      show
        3 * ((3 : R) ^ j * y) ^ 2 - 3 ^ (2 * j + 1) * r.val ^ 2 =
          3 ^ (2 * j + 1) * (y ^ 2 - r.val ^ 2)
        by rw [pow_succ 3 (2 * j), Nat.mul_comm 2 j, pow_mul]; ring,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))]
  have cancel (y z : R) :
    red (j + k + 1) (3 ^ j * y) = red (j + k + 1) (3 ^ j * z) ↔
      red (k + 1) y = red (k + 1) z := by
    rw [eqRed, eqRed, ← mul_sub, show j + k + 1 = j + (k + 1) by omega, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))]
  by_cases div : (3 : R) ^ j ∣ x
  · obtain ⟨y, rfl⟩ := div; rw [iff, unitRoots, cancel, ← mul_neg, cancel]
  · have no (z : R) : red (j + k + 1) x ≠ red (j + k + 1) (3 ^ j * z) := by
      intro eq
      apply div
      exact
        (dvd_sub_left (dvd_mul_right _ _)).mp
          ((pow_dvd_pow _ (by omega : j ≤ j + k + 1)).trans ((eqRed ..).mp eq))
    rw [← mul_neg]; simp only [no, or_self, iff_false]; intro eq; apply div
    by_cases z : x = 0
    · simp [z]
    · rw [dvdVal j z]; by_contra less
      have val : (3 * x ^ 2).valuation = 1 + 2 * x.valuation := by
        rw [PadicInt.valuation_mul (by norm_num : (3 : R) ≠ 0) (pow_ne_zero _ z),
          show (3 : R).valuation = 1 from PadicInt.valuation_p, valuation_pow]
      let m := 2 * j + 1
      have down :=
        (pow_dvd_pow (3 : R) (by omega : m ≤ 2 * j + k + 2)).trans ((eqRed ..).mp eq)
      have d : (3 : R) ^ m ∣ 3 * x ^ 2 := (dvd_sub_left (dvd_mul_right _ _)).mp down
      have hh :=
        (dvdVal m (mul_ne_zero (by norm_num : (3 : R) ≠ 0) (pow_ne_zero _ z))).mp d
      dsimp [m] at hh; omega

private noncomputable abbrev castDown {m n : ℕ} (h : m ≤ n) :=
  ZMod.castHom (pow_dvd_pow 3 h) (Z m)

private lemma sys {m n : ℕ} (h : m ≤ n) (x : R) : castDown h (red n x) = red m x :=
  PadicInt.cast_toZModPow m n h x

private lemma liftExists (n : ℕ) (x : Z n) : ∃ y : R, red n y = x :=
  ⟨(x.val : R), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

private lemma fiberSize {m n : ℕ} (h : m ≤ n) (b : Z m) :
    Nat.card { x : Z n // castDown h x = b } = 3 ^ (n - m) := by
  let f := (castDown h).toAddMonoidHom
  have sur : Function.Surjective f := ZMod.castHom_surjective (pow_dvd_pow 3 h)
  have eq := AddSubgroup.card_ker_mul_card_of_surjective sur
  rw [Nat.card_zmod, Nat.card_zmod] at eq
  apply (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective sur b)).trans
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ m)
  rw [eq, ← pow_add, Nat.sub_add_cancel h]

private abbrev fiber (n : ℕ) (a : Z n) :=
  { x : Z n // 3 * x ^ 2 = a }

private lemma zeroCount (n : ℕ) : Nat.card (fiber n 0) = 3 ^ (n - n / 2) := by
  let h := Nat.div_le_self n 2
  have test (x : Z n) : 3 * x ^ 2 = 0 ↔ castDown h x = 0 := by
    obtain ⟨y, rfl⟩ := liftExists n x; rw [sys]; convert zeroCriterion n y using 2
    simp [map_ofNat]
  exact
    (Nat.card_congr
          (Equiv.subtypeEquiv (Equiv.refl _) (p := fun x : Z n => 3 * x ^ 2 = 0) (q :=
            fun x => castDown h x = 0) test)).trans
      (fiberSize h 0)

private lemma signedCount (j k : ℕ) (r : Rˣ) :
    Nat.card (fiber (2 * j + k + 2) (red (2 * j + k + 2) (3 ^ (2 * j + 1) * r.val ^ 2))) =
      2 * 3 ^ (j + 1) := by
  classical
  let m := j + k + 1; let n := 2 * j + k + 2; have mn : m ≤ n := by dsimp [m, n]; omega
  let a := red m (3 ^ j * r.val); let b := red m (-(3 ^ j * r.val))
  have ab : a ≠ b := by
    intro h; have dv := (eqRed m _ _).mp h
    rw [sub_neg_eq_add, ← two_mul, mul_left_comm,
      show m = j + (k + 1) by dsimp [m]; omega, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))] at dv
    have bad := (dvd_pow_self (3 : R) (Nat.succ_ne_zero k)).trans dv
    have eq := (eq3 (2 * r.val) 0).mpr (by simpa using bad)
    rw [map_mul, map_ofNat, map_zero] at eq
    exact (mul_ne_zero (by decide) ((unit3 _).mpr r.isUnit)) eq
  let t := red n (3 ^ (2 * j + 1) * r.val ^ 2)
  let s := fun x : Z n => castDown mn x = a ∨ castDown mn x = b
  have test (x : Z n) : 3 * x ^ 2 = t ↔ s x := by
    obtain ⟨y, rfl⟩ := liftExists n x
    change 3 * (red n y) ^ 2 = t ↔ castDown mn (red n y) = a ∨ castDown mn (red n y) = b
    rw [sys]; convert signedBalls j k r y using 2; simp [n, map_ofNat]
  let g :=
    Equiv.subtypeEquiv (Equiv.refl _) (p := fun x : Z n => 3 * x ^ 2 = t) (q := s) test
  let e :
    { x : Z n // castDown mn x = a } ⊕ { x : Z n // castDown mn x = b } ≃ { x // s x } :=
    { toFun :=
        Sum.elim (fun x => ⟨x.val, Or.inl x.property⟩)
          (fun x => ⟨x.val, Or.inr x.property⟩)
      invFun := fun x =>
        if h : castDown mn x.val = a then Sum.inl ⟨x.val, h⟩
        else Sum.inr ⟨x.val, x.property.resolve_left h⟩
      left_inv := by
        rintro (x | x)
        · dsimp only [Sum.elim_inl]; rw [dite_eq_left x.property]
        · dsimp only [Sum.elim_inr]
          rw [dite_eq_right (fun eq => ab (eq.symm.trans x.property))]
      right_inv := by intro x; dsimp only; split <;> rfl }
  rw [show
      Nat.card
          (fiber (2 * j + k + 2) (red (2 * j + k + 2) (3 ^ (2 * j + 1) * r.val ^ 2))) =
        _
      from Nat.card_congr (g.trans e.symm),
    Nat.card_sum, fiberSize, fiberSize]
  have eq : n - m = j + 1 := by dsimp [n, m]; omega
  rw [eq]; ring

private lemma nonzeroCount {v n : ℕ} (u : Rˣ) (vn : v < n) :
    Nat.card (fiber n (red n (3 ^ v * u.val))) =
      if Odd v ∧ (red3 u.val = 1) then 2 * 3 ^ (v / 2 + 1) else 0 := by
  classical
  by_cases good : Odd v ∧ (red3 u.val = 1)
  · rw [ite_eq_left good]; obtain ⟨j, hj⟩ := good.1
    obtain ⟨r, hr⟩ :=
      PadicInt.isSquare_of_isSquare_toZMod (p := 3) (by decide) ((unit3 _).mpr u.isUnit)
        ((resSquares _).mpr good.2).2
    have ru : IsUnit r := isUnit_of_mul_isUnit_left (hr ▸ u.isUnit); let b := ru.unit
    have eq : u.val = b.val ^ 2 := by rw [pow_two]; exact hr
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * j + k + 2 := ⟨n - (2 * j + 2), by omega⟩; subst v n
    rw [eq, show (2 * j + 1) / 2 = j by omega]; exact signedCount j k b
  · rw [ite_eq_right good]
    let _eisensteinTernaryEmptyFiber : IsEmpty (fiber n (red n (3 ^ v * u.val))) :=
      ⟨fun x => by
        obtain ⟨y, hy⟩ := liftExists n x.val
        have hh : red n (3 * y ^ 2) = red n (3 ^ v * u.val) := by
          rw [map_mul, map_pow, map_ofNat, hy]; exact x.property
        obtain ⟨j, e, sg, _⟩ := necessary vn u y hh.symm; exact good ⟨⟨j, e⟩, sg⟩⟩
    exact Nat.card_of_isEmpty

private lemma finiteCounts {n : ℕ} (a : Z n) (anz : a ≠ 0) :
    let v := a.val.factorization 3
    let u := (a.val / 3 ^ v : ℕ)
    Nat.card (fiber n a) =
      if Odd v ∧ ((u : ZMod 3) = 1) then 2 * 3 ^ (v / 2 + 1) else 0 := by
  intro v u; have nz : a.val ≠ 0 := by simpa using anz
  have dv : ¬3 ∣ u := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) nz
  have hu : IsUnit (u : R) :=
    PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr
        ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr dv))
  have eq : 3 ^ v * u = a.val := Nat.ordProj_mul_ordCompl_eq_self ..
  have vn : v < n := by
    by_contra h
    have d := (pow_dvd_pow 3 (by omega : n ≤ v)).trans (dvd_mul_right (3 ^ v) u)
    rw [eq] at d
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) (ZMod.val_lt a)) d
  have e : red n (3 ^ v * hu.unit.val) = a := by
    change red n ((3 : R) ^ v * (u : R)) = a
    rw [map_mul, map_pow, map_ofNat, map_natCast, ← Nat.cast_ofNat (R := Z n) (n := 3), ←
      Nat.cast_pow, ← Nat.cast_mul, eq, ZMod.natCast_zmod_val]
  have h := nonzeroCount hu.unit vn; rw [e] at h
  simpa only [IsUnit.unit_spec, map_natCast] using h

private abbrev E (A : Type*) [CommRing A] :=
  QuadraticAlgebra A (-1) 1

private abbrev pairs {A : Type*} [CommRing A] (t n : A) :=
  { x : E A // x.trace = t ∧ x.norm = n }

private lemma disc {A : Type*} [CommRing A] (x : E A) :
    4 * x.norm - x.trace ^ 2 = 3 * x.im ^ 2 := by
  rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]; ring

private noncomputable def recover {A : Type*} [CommRing A] (h : IsUnit (2 : A))
    (t y : A) : E A :=
  ⟨(↑h.unit⁻¹ : A) * (t - y), y⟩

private lemma recTrace {A : Type*} [CommRing A] (h : IsUnit (2 : A)) (t y : A) :
    (recover h t y).trace = t := by
  have e : (2 : A) * (↑h.unit⁻¹ : A) = 1 := by exact h.unit.val_inv
  change 2 * ((↑h.unit⁻¹ : A) * (t - y)) + 1 * y = t; rw [← mul_assoc, e]; ring

private lemma twoUnit (k : ℕ) : IsUnit (2 : Z k) := by
  exact_mod_cast
    (ZMod.unitOfCoprime 2 (n := 3 ^ k) ((by decide : Nat.Coprime 2 3).pow_right k)).isUnit

private noncomputable def extract (k : ℕ) (t n : Z k) :
    pairs t n ≃ fiber k (4 * n - t ^ 2) := by
  let h := twoUnit k
  refine
    { toFun := fun x => ⟨x.val.im, by rw [← disc, x.property.1, x.property.2]⟩,
      invFun := fun y => ⟨recover h t y.val, recTrace h t y.val, ?_⟩, left_inv := ?_,
      right_inv := fun _ => rfl }
  · have d := disc (recover h t y.val); rw [recTrace] at d
    change 4 * _ - t ^ 2 = 3 * y.val ^ 2 at d; rw [y.property] at d
    apply (h.mul h).mul_left_cancel; change 2 * 2 * _ = 2 * 2 * n; linear_combination d
  · intro ⟨x, hx⟩; apply Subtype.ext; apply QuadraticAlgebra.ext
    · have e : (2 : Z k) * (↑h.unit⁻¹ : Z k) = 1 := h.unit.val_inv
      apply h.mul_left_cancel; change 2 * ((↑h.unit⁻¹ : Z k) * (t - x.im)) = 2 * x.re
      rw [← mul_assoc, e, one_mul]; have tr := hx.1; change 2 * x.re + 1 * x.im = t at tr
      linear_combination -tr
    · rfl

private lemma padicFiber (x : E R) :
    x.trace = 1 ∧ x.norm = 1 ↔ x = ⟨0, 1⟩ ∨ x = ⟨1, -1⟩ := by
  constructor
  · intro ⟨tr, no⟩; have d := disc x; rw [tr, no] at d
    have s : (x.im - 1) * (x.im + 1) = 0 := by
      apply mul_left_cancel₀ (show (3 : R) ≠ 0 by norm_num); linear_combination -d
    have t : 2 * x.re + x.im = 1 := by
      simpa only [QuadraticAlgebra.trace_def, one_mul] using tr
    rcases mul_eq_zero.mp s with a | a
    · left; have e : x.im = 1 := sub_eq_zero.mp a; rw [e] at t
      apply QuadraticAlgebra.ext
      · change x.re = 0
        apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num); linear_combination t
      · exact e
    · right; have e : x.im = -1 := by linear_combination a
      rw [e] at t; apply QuadraticAlgebra.ext
      · change x.re = 1
        apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num); linear_combination t
      · exact e
  · rintro (rfl | rfl) <;>
      norm_num [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]

/-- **Counting ternary trace and norm fibers in the Eisenstein integers.**
Use the integral basis consisting of one and a primitive sixth root of unity,
so that an element with coordinates $a,b$ has trace $2a+b$ and norm
$a^2+ab+b^2$. In the quotient modulo $3^k$ prescribe trace $t$ and norm $n$,
and put $D=4n-t^2$. When this residue vanishes there are
$3^{k-\lfloor k/2\rfloor}$ elements. Otherwise let $v$ be its ternary
valuation. There are $2\cdot3^{1+\lfloor v/2\rfloor}$ elements if $v$ is odd
and the first nonzero ternary digit is one; in every other case there are none.

The sixth root's pair of trace one and norm one has three preimages modulo
three, and six modulo every higher power. Only the two conjugate roots have
this trace and norm over the three-adic integers.

Source: Robert B. Ash, [*A Course in Algebraic Number Theory*](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter2.pdf#page=5),
§2.1, problem 2, p. 5, and §2.3.11, pp. 11–12 (not read; unverified). The exercise asks for the
trace of the primitive sixth root. The simultaneous fiber counts are deductions. -/
public theorem ternary_trace_and_norm_fibers_in_the_eisenstein_integers :
    let _ternaryFiberPrime : Fact (Nat.Prime 3) := ⟨by decide⟩
    (∀ (k : ℕ) (t n : ZMod (3 ^ k)),
        let d := 4 * n - t ^ 2
        Nat.card
            { x : QuadraticAlgebra (ZMod (3 ^ k)) (-1) 1 // x.trace = t ∧ x.norm = n } =
          if d = 0 then 3 ^ (k - k / 2)
          else
            let v := d.val.factorization 3
            if Odd v ∧ ((d.val / 3 ^ v : ℕ) : ZMod 3) = 1 then 2 * 3 ^ (v / 2 + 1)
            else 0) ∧
      (∀ k : ℕ,
          Nat.card
              { x : QuadraticAlgebra (ZMod (3 ^ (k + 1))) (-1) 1 //
                x.trace = 1 ∧ x.norm = 1 } =
            if k = 0 then 3 else 6) ∧
        (∀ x : QuadraticAlgebra ℤ_[3] (-1) 1,
          x.trace = 1 ∧ x.norm = 1 ↔ x = ⟨0, 1⟩ ∨ x = ⟨1, -1⟩) := by
  intro _ternaryFiberPrime; refine ⟨?_, ?_, padicFiber⟩
  · intro k t n d
    rw [show Nat.card { x : E (Z k) // x.trace = t ∧ x.norm = n } = _ from
        Nat.card_congr (extract k t n)]
    by_cases z : d = 0
    · rw [ite_eq_left z]; change Nat.card (fiber k d) = _; rw [z]; exact zeroCount k
    · rw [ite_eq_right z]; exact finiteCounts d z
  · intro k
    rw [show Nat.card { x : E (Z (k + 1)) // x.trace = 1 ∧ x.norm = 1 } = _ from
        Nat.card_congr (extract _ 1 1)]
    cases k with
    | zero =>
      change Nat.card (fiber 1 (4 * 1 - 1 ^ 2)) = 3
      rw [show (4 * 1 - 1 ^ 2 : Z 1) = 0 by decide]; exact zeroCount 1
    | succ k =>
      have h := signedCount 0 k 1
      rw [show 2 * 0 + k + 2 = k + 2 by omega] at h
      norm_num only [mul_zero, zero_add, Units.val_one, one_pow, pow_one, mul_one,
        map_ofNat] at h
      change Nat.card (fiber (k + 2) (4 * 1 - 1 ^ 2)) = 6
      rw [show (4 * 1 - 1 ^ 2 : Z (k + 2)) = 3 by ring]; exact h


end EisensteinFiber
