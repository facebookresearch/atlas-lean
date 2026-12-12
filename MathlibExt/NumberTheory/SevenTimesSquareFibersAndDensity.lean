/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Fibers and density of seven times a square

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 7, Exercise 7-3.
-/

namespace PadicInt
open MeasureTheory Finset
open scoped ENNReal
private instance sevenSquarePrime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private abbrev R :=
  ℤ_[7]

private abbrev Z (n : ℕ) :=
  ZMod (7 ^ n)

private noncomputable abbrev red (n : ℕ) : R →+* Z n :=
  PadicInt.toZModPow n

private noncomputable abbrev red7 : R →+* ZMod 7 :=
  PadicInt.toZMod

private lemma eqRed (n : ℕ) (x y : R) : red n x = red n y ↔ (7 : R) ^ n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow,
    Ideal.mem_span_singleton]
  rfl

private lemma eq7 (x y : R) : red7 x = red7 y ↔ (7 : R) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  rfl

private lemma unit7 (u : R) : red7 u ≠ 0 ↔ IsUnit u := by
  change ¬u ∈ RingHom.ker red7 ↔ _; rw [ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact not_not

private lemma resSquares (u : ZMod 7) : u ≠ 0 ∧ IsSquare u ↔ u = 1 ∨ u = 2 ∨ u = 4 := by
  decide +revert +kernel

private lemma vunit (u : Rˣ) : (u.val : R).valuation = 0 := by
  have e := PadicInt.valuation_mul (x := u.val) (y := u.inv) u.ne_zero (u⁻¹).ne_zero
  rw [u.val_inv, PadicInt.valuation_one] at e; omega

private lemma dvdVal (j : ℕ) {x : R} (hx : x ≠ 0) : (7 : R) ^ j ∣ x ↔ j ≤ x.valuation :=
  (Ideal.mem_span_singleton.symm.trans (PadicInt.mem_span_pow_iff_le_valuation x hx j))

private lemma pVal (j : ℕ) (y : Rˣ) : ((7 : R) ^ j * y.val).valuation = j :=
  (PadicInt.valuation_p_pow_mul j y.val y.ne_zero).trans (by rw [vunit, Nat.add_zero])

private lemma sameOrder {v w n : ℕ} (vn : v < n) (u s : Rˣ)
    (he : red n ((7 : R) ^ v * u.val) = red n (7 ^ w * s.val)) : v = w := by
  have zero (j : ℕ) (k : ℕ) (y : Rˣ) : (7 : R) ^ j ∣ 7 ^ k * y.val ↔ j ≤ k := by
    rw [dvdVal j (mul_ne_zero (pow_ne_zero _ (by norm_num)) y.ne_zero), pVal]
  have same (j : ℕ) (hj : j ≤ n) : j ≤ v ↔ j ≤ w := by
    have dv := (pow_dvd_pow (7 : R) hj).trans ((eqRed ..).mp he)
    rw [← zero j v u, ← zero j w s]
    exact ⟨fun h => (dvd_sub_right h).mp dv, fun h => (dvd_sub_left h).mp dv⟩
  have lo := (same v vn.le).mp le_rfl; have hi := (same (v + 1) vn).mpr; omega

private lemma zeroCriterion (n : ℕ) (x : R) : red n (7 * x ^ 2) = 0 ↔ red (n / 2) x = 0 := by
  by_cases xz : x = 0; · simp [xz]
  have h : 7 * x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ xz)
  rw [← map_zero (red n), eqRed, sub_zero, ← map_zero (red (n / 2)), eqRed, sub_zero,
    dvdVal _ h, dvdVal _ xz, PadicInt.valuation_mul (by norm_num) (pow_ne_zero _ xz),
    show (7 : R).valuation = 1 from PadicInt.valuation_p, PadicInt.valuation_pow]
  omega

private lemma necessary {n v : ℕ} (vn : v < n) (u : Rˣ) (x : R)
    (h : red n ((7 : R) ^ v * u.val) = red n (7 * x ^ 2)) :
    ∃ j,
      v = 2 * j + 1 ∧
        (red7 u.val = 1 ∨ red7 u.val = 2 ∨ red7 u.val = 4) ∧ x.valuation = j := by
  have un : red n ((7 : R) ^ v * u.val) ≠ 0 := by
    intro hz
    rw [← map_zero (red n), eqRed, sub_zero,
      dvdVal _ (mul_ne_zero (pow_ne_zero _ (by norm_num)) u.ne_zero), pVal] at hz
    omega
  have xn : x ≠ 0 := by intro z; apply un; rw [h, z]; simp
  let t := unitCoeff xn; let j := x.valuation
  have sp : 7 * x ^ 2 = (7 : R) ^ (2 * j + 1) * (t ^ 2 : Rˣ).val := by
    conv_lhs => rw [unitCoeff_spec xn]
    change 7 * (t.val * 7 ^ j) ^ 2 = 7 ^ (2 * j + 1) * t.val ^ 2
    rw [pow_succ 7 (2 * j), Nat.mul_comm 2 j, pow_mul]; ring
  have ev := sameOrder vn u (t ^ 2) (h.trans (congrArg (red n) sp))
  refine ⟨j, ev, ?_, rfl⟩
  have dv := (eqRed n _ _).mp (h.trans (congrArg (red n) sp)); rw [← ev, ← mul_sub] at dv
  have dv' := (pow_dvd_pow (7 : R) vn).trans dv
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))] at dv'
  have e := (eq7 ..).mpr dv'; apply (resSquares _).mp
  exact
    ⟨(unit7 _).mpr u.isUnit,
      ⟨red7 t.val, by rw [e, Units.val_pow_eq_pow_val, map_pow, pow_two]⟩⟩

private lemma unitRoots (m : ℕ) (y : R) (r : Rˣ) :
    red m (y ^ 2) = red m (r.val ^ 2) ↔
      red m y = red m r.val ∨ red m y = red m (-r.val) := by
  constructor
  · intro eq; have dv := (eqRed m _ _).mp eq; rw [sq_sub_sq] at dv
    have good : IsUnit (y + r.val) ∨ IsUnit (y - r.val) := by
      by_contra! no; have a := not_imp_not.mpr (unit7 _).mp no.1
      have b := not_imp_not.mpr (unit7 _).mp no.2
      push Not at a b; rw [map_add] at a; rw [map_sub] at b
      have u := (unit7 _).mpr r.isUnit
      have z : (2 : ZMod 7) * red7 r.val = 0 := by linear_combination a - b
      exact (mul_ne_zero (by decide) u) z
    rcases good with g | g
    · left; apply (eqRed ..).mpr; exact g.dvd_mul_left.mp dv
    · right; apply (eqRed ..).mpr; rw [sub_neg_eq_add]; exact g.dvd_mul_right.mp dv
  · rintro (eq | eq) <;> simp only [map_pow, eq, map_neg, even_two.neg_pow]

private lemma signedBalls (j k : ℕ) (r : Rˣ) (x : R) :
    red (2 * j + k + 2) (7 * x ^ 2) = red (2 * j + k + 2) (7 ^ (2 * j + 1) * r.val ^ 2) ↔
      red (j + k + 1) x = red (j + k + 1) (7 ^ j * r.val) ∨
        red (j + k + 1) x = red (j + k + 1) (-(7 ^ j * r.val)) := by
  have eqn : 2 * j + k + 2 = (2 * j + 1) + (k + 1) := by omega
  have iff (y : R) :
    red (2 * j + k + 2) (7 * (7 ^ j * y) ^ 2) =
        red (2 * j + k + 2) (7 ^ (2 * j + 1) * r.val ^ 2) ↔
      red (k + 1) (y ^ 2) = red (k + 1) (r.val ^ 2) := by
    rw [eqRed, eqRed, eqn, pow_add,
      show
        7 * ((7 : R) ^ j * y) ^ 2 - 7 ^ (2 * j + 1) * r.val ^ 2 =
          7 ^ (2 * j + 1) * (y ^ 2 - r.val ^ 2)
        by rw [pow_succ 7 (2 * j), Nat.mul_comm 2 j, pow_mul]; ring,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))]
  have cancel (y z : R) :
    red (j + k + 1) (7 ^ j * y) = red (j + k + 1) (7 ^ j * z) ↔
      red (k + 1) y = red (k + 1) z := by
    rw [eqRed, eqRed, ← mul_sub, show j + k + 1 = j + (k + 1) by omega, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))]
  by_cases div : (7 : R) ^ j ∣ x
  · obtain ⟨y, rfl⟩ := div; rw [iff, unitRoots, cancel, ← mul_neg, cancel]
  · have no (z : R) : red (j + k + 1) x ≠ red (j + k + 1) (7 ^ j * z) := by
      intro eq
      apply div
      exact
        (dvd_sub_left (dvd_mul_right _ _)).mp
          ((pow_dvd_pow _ (by omega : j ≤ j + k + 1)).trans ((eqRed ..).mp eq))
    rw [← mul_neg]; simp only [no, or_self, iff_false]; intro eq; apply div
    by_cases z : x = 0
    · simp [z]
    · rw [dvdVal j z]; by_contra less
      have val : (7 * x ^ 2).valuation = 1 + 2 * x.valuation := by
        rw [PadicInt.valuation_mul (by norm_num : (7 : R) ≠ 0) (pow_ne_zero _ z),
          show (7 : R).valuation = 1 from PadicInt.valuation_p, valuation_pow]
      let m := 2 * j + 1
      have down :=
        (pow_dvd_pow (7 : R) (by omega : m ≤ 2 * j + k + 2)).trans ((eqRed ..).mp eq)
      have d : (7 : R) ^ m ∣ 7 * x ^ 2 := (dvd_sub_left (dvd_mul_right _ _)).mp down
      have hh :=
        (dvdVal m (mul_ne_zero (by norm_num : (7 : R) ≠ 0) (pow_ne_zero _ z))).mp d
      dsimp [m] at hh; omega

private noncomputable abbrev castDown {m n : ℕ} (h : m ≤ n) :=
  ZMod.castHom (pow_dvd_pow 7 h) (Z m)

private lemma sys {m n : ℕ} (h : m ≤ n) (x : R) : castDown h (red n x) = red m x :=
  PadicInt.cast_toZModPow m n h x

private lemma liftExists (n : ℕ) (x : Z n) : ∃ y : R, red n y = x :=
  ⟨(x.val : R), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

private lemma fiberSize {m n : ℕ} (h : m ≤ n) (b : Z m) :
    Nat.card { x : Z n // castDown h x = b } = 7 ^ (n - m) := by
  let f := (castDown h).toAddMonoidHom
  have sur : Function.Surjective f := ZMod.castHom_surjective (pow_dvd_pow 7 h)
  have eq := AddSubgroup.card_ker_mul_card_of_surjective sur
  rw [Nat.card_zmod, Nat.card_zmod] at eq
  apply (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective sur b)).trans
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 7 ^ m)
  rw [eq, ← pow_add, Nat.sub_add_cancel h]

private abbrev fiber (n : ℕ) (a : Z n) :=
  { x : Z n // 7 * x ^ 2 = a }

private lemma zeroCount (n : ℕ) : Nat.card (fiber n 0) = 7 ^ (n - n / 2) := by
  let h := Nat.div_le_self n 2
  have test (x : Z n) : 7 * x ^ 2 = 0 ↔ castDown h x = 0 := by
    obtain ⟨y, rfl⟩ := liftExists n x; rw [sys]; convert zeroCriterion n y using 2
    simp [map_ofNat]
  exact
    (Nat.card_congr
          (Equiv.subtypeEquiv (Equiv.refl _) (p := fun x : Z n => 7 * x ^ 2 = 0) (q :=
            fun x => castDown h x = 0) test)).trans
      (fiberSize h 0)

private lemma signedCount (j k : ℕ) (r : Rˣ) :
    Nat.card (fiber (2 * j + k + 2) (red (2 * j + k + 2) (7 ^ (2 * j + 1) * r.val ^ 2))) =
      2 * 7 ^ (j + 1) := by
  classical
  let m := j + k + 1; let n := 2 * j + k + 2; have mn : m ≤ n := by dsimp [m, n]; omega
  let a := red m (7 ^ j * r.val); let b := red m (-(7 ^ j * r.val))
  have ab : a ≠ b := by
    intro h; have dv := (eqRed m _ _).mp h
    rw [sub_neg_eq_add, ← two_mul, mul_left_comm,
      show m = j + (k + 1) by dsimp [m]; omega, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))] at dv
    have bad := (dvd_pow_self (7 : R) (Nat.succ_ne_zero k)).trans dv
    have eq := (eq7 (2 * r.val) 0).mpr (by simpa using bad)
    rw [map_mul, map_ofNat, map_zero] at eq
    exact (mul_ne_zero (by decide) ((unit7 _).mpr r.isUnit)) eq
  let t := red n (7 ^ (2 * j + 1) * r.val ^ 2)
  let s := fun x : Z n => castDown mn x = a ∨ castDown mn x = b
  have test (x : Z n) : 7 * x ^ 2 = t ↔ s x := by
    obtain ⟨y, rfl⟩ := liftExists n x
    change 7 * (red n y) ^ 2 = t ↔ castDown mn (red n y) = a ∨ castDown mn (red n y) = b
    rw [sys]; convert signedBalls j k r y using 2; simp [n, map_ofNat]
  let g :=
    Equiv.subtypeEquiv (Equiv.refl _) (p := fun x : Z n => 7 * x ^ 2 = t) (q := s) test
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
          (fiber (2 * j + k + 2) (red (2 * j + k + 2) (7 ^ (2 * j + 1) * r.val ^ 2))) =
        _
      from Nat.card_congr (g.trans e.symm),
    Nat.card_sum, fiberSize, fiberSize]
  have eq : n - m = j + 1 := by dsimp [n, m]; omega
  rw [eq]; ring

private lemma nonzeroCount {v n : ℕ} (u : Rˣ) (vn : v < n) :
    Nat.card (fiber n (red n (7 ^ v * u.val))) =
      if Odd v ∧ (red7 u.val = 1 ∨ red7 u.val = 2 ∨ red7 u.val = 4) then
        2 * 7 ^ (v / 2 + 1)
      else 0 := by
  classical
  by_cases good : Odd v ∧ (red7 u.val = 1 ∨ red7 u.val = 2 ∨ red7 u.val = 4)
  · rw [ite_eq_left good]; obtain ⟨j, hj⟩ := good.1
    obtain ⟨r, hr⟩ :=
      PadicInt.isSquare_of_isSquare_toZMod (p := 7) (by decide) ((unit7 _).mpr u.isUnit)
        ((resSquares _).mpr good.2).2
    have ru : IsUnit r := isUnit_of_mul_isUnit_left (hr ▸ u.isUnit); let b := ru.unit
    have eq : u.val = b.val ^ 2 := by rw [pow_two]; exact hr
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * j + k + 2 := ⟨n - (2 * j + 2), by omega⟩; subst v n
    rw [eq, show (2 * j + 1) / 2 = j by omega]; exact signedCount j k b
  · rw [ite_eq_right good]
    let _sevenSquareEmptyFiber : IsEmpty (fiber n (red n (7 ^ v * u.val))) :=
      ⟨fun x => by
        obtain ⟨y, hy⟩ := liftExists n x.val
        have hh : red n (7 * y ^ 2) = red n (7 ^ v * u.val) := by
          rw [map_mul, map_pow, map_ofNat, hy]; exact x.property
        obtain ⟨j, e, sg, _⟩ := necessary vn u y hh.symm; exact good ⟨⟨j, e⟩, sg⟩⟩
    exact Nat.card_of_isEmpty

private abbrev ball (n : ℕ) (b : R) :=
  {x : R | red n x = red n b}

private lemma closedBall (n : ℕ) (b : R) : IsClosed (ball n b) := by
  have e : ball n b = {x : R | ‖x - b‖ ≤ (7 : ℝ) ^ (-(n : ℤ))} := by
    ext x
    exact
      (eqRed n x b).trans
        (Ideal.mem_span_singleton.symm.trans
          (PadicInt.norm_le_pow_iff_mem_span_pow (x - b) n).symm)
  rw [e]; exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const

private noncomputable local instance sevenSquareBorel : MeasurableSpace R :=
  borel R

private local instance sevenSquareBorelSpace : BorelSpace R :=
  ⟨rfl⟩

private lemma ballMass (μ : Measure R) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (n : ℕ) (b : R) : μ (ball n b) = 1 / (7 : ℝ≥0∞) ^ n := by
  classical
  let f (a : Z n) := ball n (a.val : R)
  have eq (a : Z n) : μ (f a) = μ (ball n b) := by
    rw [← measure_preimage_add μ (b - (a.val : R)) (ball n b)]; congr 1; ext x
    change red n x = red n (a.val : R) ↔ red n (b - (a.val : R) + x) = red n b
    rw [map_add, map_sub]; constructor <;> intro h <;> linear_combination h
  have dis : Pairwise (Function.onFun Disjoint f) := by
    intro a c ne
    apply Set.disjoint_left.mpr; intro x h₁ h₂; apply ne
    have e := (show red n x = red n (a.val : R) from h₁).symm.trans h₂
    simpa only [map_natCast, ZMod.natCast_zmod_val] using e
  have union : (⋃ a, f a) = Set.univ := by
    apply Set.eq_univ_of_forall; intro x
    apply Set.mem_iUnion.mpr; refine ⟨red n x, ?_⟩
    change red n x = red n ((red n x).val : R); rw [map_natCast, ZMod.natCast_zmod_val]
  have sum :=
    measure_iUnion (μ := μ) dis (fun a => (closedBall n (a.val : R)).measurableSet)
  rw [union, measure_univ, tsum_fintype] at sum; simp_rw [eq] at sum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at sum
  exact (ENNReal.eq_div_iff (by positivity) (by finiteness)).mpr sum.symm

private def digits : Fin 3 → ℕ :=
  ![1, 2, 4]

private lemma digunit (i : Fin 3) : IsUnit (digits i : R) :=
  PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (by fin_cases i <;> decide))

private noncomputable def shell (k : ℕ) (i : Fin 3) : Set R :=
  ball (2 * k + 2) ((7 : R) ^ (2 * k + 1) * digits i)

private lemma descr (k : ℕ) (i : Fin 3) (x : R) :
    x ∈ shell k i ↔
      ∃ u : Rˣ, x = 7 ^ (2 * k + 1) * u.val ∧ red7 u.val = (digits i : ZMod 7) := by
  let v := 2 * k + 1; have eqn : 2 * k + 2 = v + 1 := by omega
  change red (2 * k + 2) x = red (2 * k + 2) (7 ^ v * (digits i : R)) ↔ _
  rw [eqRed, eqn, pow_succ]
  constructor
  · rintro ⟨h, eq⟩; let w : R := digits i + 7 * h
    have ew : x = 7 ^ v * w := by dsimp [w]; linear_combination eq
    have er : red7 w = (digits i : ZMod 7) := by
      simp [w, map_ofNat, show (7 : ZMod 7) = 0 from rfl]
    have non : (digits i : ZMod 7) ≠ 0 := by fin_cases i <;> decide
    let unit := (unit7 w).mp (er ▸ non); exact ⟨unit.unit, ew, er⟩
  · rintro ⟨u, rfl, er⟩
    rw [← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))]; apply (eq7 ..).mp
    rw [er, map_natCast]

private lemma image :
    Set.range (fun x : R => 7 * x ^ 2) =
      ({0} : Set R) ∪ (⋃ z : ℕ × Fin 3, shell z.1 z.2) := by
  ext x; constructor
  · rintro ⟨y, rfl⟩; by_cases zero : y = 0; · left; simp [zero]
    right; let u := unitCoeff zero; let k := y.valuation
    have res :=
      (resSquares _).mp
        (show red7 (u ^ 2 : Rˣ).val ≠ 0 ∧ IsSquare (red7 (u ^ 2 : Rˣ).val) from
          ⟨(unit7 _).mpr (u ^ 2).isUnit, ⟨red7 u.val, by simp [pow_two]⟩⟩)
    have e : 7 * y ^ 2 = 7 ^ (2 * k + 1) * (u ^ 2 : Rˣ).val := by
      conv_lhs => rw [unitCoeff_spec zero]
      change 7 * (u.val * 7 ^ k) ^ 2 = 7 ^ (2 * k + 1) * u.val ^ 2
      rw [pow_succ 7 (2 * k), Nat.mul_comm 2 k, pow_mul]; ring
    apply Set.mem_iUnion.mpr; rcases res with h | h | h
    · exact ⟨(k, 0), (descr ..).mpr ⟨_, e, h⟩⟩
    · exact ⟨(k, 1), (descr ..).mpr ⟨_, e, h⟩⟩
    · exact ⟨(k, 2), (descr ..).mpr ⟨_, e, h⟩⟩
  · rintro (h | h); · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨0, by ring⟩
    obtain ⟨⟨k, i⟩, hi⟩ := Set.mem_iUnion.mp h
    obtain ⟨u, rfl, er⟩ := (descr k i x).mp hi
    have sq : IsSquare (red7 u.val) := by rw [er]; fin_cases i <;> decide +kernel
    obtain ⟨r, hr⟩ :=
      PadicInt.isSquare_of_isSquare_toZMod (by decide : 7 ≠ 2) ((unit7 _).mpr u.isUnit)
        sq
    refine ⟨7 ^ k * r, ?_⟩; rw [hr, pow_succ 7 (2 * k), Nat.mul_comm 2 k, pow_mul]; ring

private lemma mass (μ : Measure R) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    μ (Set.range (fun x : R => 7 * x ^ 2)) = 1 / 16 := by
  classical
  have null : μ ({0} : Set R) = 0 := by
    apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (r := (7 : ℝ≥0∞)⁻¹) (by norm_num)
    intro n
    have h :=
      measure_mono (μ := μ)
        (show ({0} : Set R) ⊆ ball n 0 from Set.singleton_subset_iff.mpr rfl)
    rw [ballMass] at h; simpa [ENNReal.inv_pow] using h
  have dis : Pairwise (Function.onFun Disjoint (fun z : ℕ × Fin 3 => shell z.1 z.2)) := by
    rintro ⟨k, i⟩ ⟨l, j⟩ ne; apply Set.disjoint_left.mpr; intro x h g
    obtain ⟨u, e, f⟩ := (descr ..).mp h; obtain ⟨w, a, b⟩ := (descr ..).mp g
    have val := congrArg PadicInt.valuation (e.symm.trans a); rw [pVal, pVal] at val
    have kl : k = l := by omega
    subst l
    have uw : u.val = w.val :=
      mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (7 : R) ≠ 0)) (e.symm.trans a)
    have ij := f.symm.trans ((congrArg red7 uw).trans b)
    have inj : Function.Injective (fun i : Fin 3 => (digits i : ZMod 7)) := by
      decide +kernel
    exact ne (Prod.ext rfl (inj ij))
  rw [image]
  rw [show
      μ (({0} : Set R) ∪ (⋃ z : ℕ × Fin 3, shell z.1 z.2)) =
        μ (⋃ z : ℕ × Fin 3, shell z.1 z.2)
      from
      le_antisymm ((measure_union_le ..).trans (by rw [null, zero_add]))
        (measure_mono Set.subset_union_right),
    measure_iUnion dis (fun z => (closedBall ..).measurableSet)]
  simp_rw [show ∀ z : ℕ × Fin 3, μ (shell z.1 z.2) = 1 / (7 : ℝ≥0∞) ^ (2 * z.1 + 2) from
      fun z => ballMass μ _ _]
  rw [tsum_prod (f := fun (n : ℕ) (_ : Fin 3) => 1 / (7 : ℝ≥0∞) ^ (2 * n + 2))]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have term (a : ℕ) :
    (3 : ℝ≥0∞) * (1 / 7 ^ (2 * a + 2)) = (3 / 49) * ((49 : ℝ≥0∞)⁻¹) ^ a := by
    rw [pow_add, pow_mul, one_div,
      ENNReal.mul_inv (by left; positivity) (by right; positivity), div_eq_mul_inv]
    norm_num; rw [ENNReal.inv_pow]; ring
  change (∑' a : ℕ, (3 : ℝ≥0∞) * (1 / 7 ^ (2 * a + 2))) = _; simp_rw [term]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have nz : (1 : ℝ≥0∞) - 49⁻¹ ≠ 0 := tsub_pos_of_lt (by norm_num) |>.ne'
  apply
    (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr nz))
        (by finiteness)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (by norm_num) (by simp), ENNReal.toReal_inv,
    ENNReal.toReal_div]
  norm_num

private lemma finiteCounts {n : ℕ} (a : Z n) (anz : a ≠ 0) :
    let v := a.val.factorization 7
    let u := (a.val / 7 ^ v : ℕ)
    Nat.card (fiber n a) =
      if Odd v ∧ ((u : ZMod 7) = 1 ∨ (u : ZMod 7) = 2 ∨ (u : ZMod 7) = 4) then
        2 * 7 ^ (v / 2 + 1)
      else 0 := by
  intro v u; have nz : a.val ≠ 0 := by simpa using anz
  have dv : ¬7 ∣ u := Nat.not_dvd_ordCompl (by decide : Nat.Prime 7) nz
  have hu : IsUnit (u : R) :=
    PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr
        ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr dv))
  have eq : 7 ^ v * u = a.val := Nat.ordProj_mul_ordCompl_eq_self ..
  have vn : v < n := by
    by_contra h
    have d := (pow_dvd_pow 7 (by omega : n ≤ v)).trans (dvd_mul_right (7 ^ v) u)
    rw [eq] at d
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) (ZMod.val_lt a)) d
  have e : red n (7 ^ v * hu.unit.val) = a := by
    change red n ((7 : R) ^ v * (u : R)) = a
    rw [map_mul, map_pow, map_ofNat, map_natCast, ← Nat.cast_ofNat (R := Z n) (n := 7), ←
      Nat.cast_pow, ← Nat.cast_mul, eq, ZMod.natCast_zmod_val]
  have h := nonzeroCount hu.unit vn; rw [e] at h
  simpa only [IsUnit.unit_spec, map_natCast] using h

/-- **Counting the fibers of seven times a square.**
Modulo a positive power of seven, the fiber over zero contains seven to the ceiling of
half the exponent elements. At a nonzero target the fiber is empty unless the valuation
is odd and the first nonzero digit is one, two, or four. In that case its size is twice
seven raised to one plus the integer part of half the valuation. In the seven-adic field
the valuation can also be negative. With additive Haar probability on the seven-adic
integers, the image of seven times a square has measure one sixteenth.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Exercise 7-3, p. 134, solution pp. 156–157. The exercise asks for solvability over
the seven-adic integers and field. The finite fiber sizes and the normalized measure are
derived here. -/
public theorem seven_times_square_fibers_and_density :
    let _sevenSquareRationalPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∀ (n : ℕ) (a : ZMod (7 ^ n)),
        Nat.card { x : ZMod (7 ^ n) // 7 * x ^ 2 = a } =
          if a = 0 then 7 ^ (n - n / 2)
          else
            let v := a.val.factorization 7
            let u : ZMod 7 := (a.val / 7 ^ v : ℕ)
            if Odd v ∧ (u = 1 ∨ u = 2 ∨ u = 4) then 2 * 7 ^ (v / 2 + 1) else 0) ∧
      (∀ (r : ℤ) (u : ℤ_[7]ˣ),
          (∃ x : ℚ_[7], 7 * x ^ 2 = (7 : ℚ_[7]) ^ r * (u.val : ℚ_[7])) ↔
            Odd r ∧
              (PadicInt.toZMod u.val = 1 ∨
                PadicInt.toZMod u.val = 2 ∨ PadicInt.toZMod u.val = 4)) ∧
        (let _sevenSquareStandardMeasurable : MeasurableSpace ℤ_[7] := borel ℤ_[7]
        ∀ (μ : Measure ℤ_[7]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ],
          μ (Set.range (fun x : ℤ_[7] => 7 * x ^ 2)) = 1 / 16) := by
  intro _sevenSquareRationalPrime; refine ⟨?_, ?_, ?_⟩
  · intro n a; by_cases z : a = 0
    · subst a; rw [ite_eq_left rfl]; exact zeroCount n
    · rw [ite_eq_right z]; exact finiteCounts a z
  · intro r u
    have eq :
      (∃ x : ℚ_[7], 7 * x ^ 2 = (7 : ℚ_[7]) ^ r * (u.val : ℚ_[7])) ↔
        IsSquare ((7 : ℚ_[7]) ^ (r - 1) * (u.val : ℚ_[7])) := by
      rw [isSquare_iff_exists_sq]; apply exists_congr; intro x
      rw [zpow_sub₀ (by norm_num), zpow_one]
      constructor <;> intro h <;> field_simp at * <;> linear_combination -h
    rw [eq]
    have crit := Padic.isSquare_zpow_mul_iff_of_ne_two (by decide : 7 ≠ 2) (r - 1) u
    rw [show
        IsSquare ((7 : ℚ_[7]) ^ (r - 1) * (u.val : ℚ_[7])) ↔
          Even (r - 1) ∧ IsSquare (red7 u.val)
        from crit]
    have res := resSquares (red7 u.val); have non := (unit7 _).mpr u.isUnit
    have parity : Even (r - 1) ↔ Odd r := by rw [Int.even_iff, Int.odd_iff]; omega
    tauto
  · intro _sevenSquareStandardMeasurable μ _ _; exact mass μ


end PadicInt
