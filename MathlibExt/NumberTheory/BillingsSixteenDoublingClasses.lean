/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilRank
public import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeil
import all MathlibExt.AlgebraicGeometry.EllipticCurve.FifteenA1SelmerBound
public import MathlibExt.AlgebraicGeometry.EllipticCurve.FunctionFieldPullback
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Billings
open WeierstrassCurve Affine ModularCurve.FifteenA1
private abbrev coeff (b : Bool) : ℚ := if b then 328 else -82
private abbrev E (b : Bool) : WeierstrassCurve ℚ := ⟨0, 0, 0, coeff b, 0⟩
private abbrev G (b : Bool) := (E b).toAffine.Point
private instance ell (b : Bool) : (E b).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  cases b <;> norm_num [E, coeff, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
private def delta (b : Bool) : G b → ℚ
  | .zero => 1
  | .some x _ _ => if x = 0 then coeff b else x
private def reps (b : Bool) : Finset ℤ := if b then {1, 2, 41, 82} else {-82, -41, -2, -1,
    1, 2, 41, 82}
private lemma noY {b : Bool} {x y : ℚ} (e : y ^ 2 = x ^ 3 + coeff b * x) (hx : x ≠ 0) : y ≠ 0 := by
  rintro rfl
  have h : x ^ 2 = -(coeff b) := by
    apply (mul_left_cancel₀ hx); linear_combination -e
  cases b
  · change x ^ 2 = 82 at h
    exact (by norm_num : ¬IsSquare (82 : ℚ)) ⟨x, by linear_combination -h⟩
  · change x ^ 2 = -328 at h; nlinarith [sq_nonneg x]
private lemma edelta {b : Bool} (P : G b) : ∃ d ∈ reps b, IsSqClass (d : ℚ) (delta b P) := by
  cases P with
  | zero => exact ⟨1, by cases b <;> decide, 1, one_ne_zero, by simp [delta]⟩
  | some x y h =>
    have e : y ^ 2 = x ^ 3 + coeff b * x := by simpa [Affine.equation_iff] using h.1
    by_cases hx : x = 0
    · cases b
      · exact ⟨-82, by decide, 1, one_ne_zero, by simp [delta, coeff, hx]⟩
      · exact ⟨82, by decide, 2, by norm_num, by norm_num [delta, coeff, hx]⟩
    · have hy := noY e hx
      have hd : x ^ 2 + coeff b ≠ 0 := by
        intro z; have y0 : y ^ 2 = 0 := by linear_combination e + x * z
        exact hy ((pow_eq_zero_iff (by decide)).mp y0)
      have eq : y ^ 2 = x * (x ^ 2 + coeff b) := by linear_combination e
      have support (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (h41 : q ≠ 41) : Even (padicValRat q x) := by
        let fq : Fact q.Prime := ⟨hp⟩
        have b0 : coeff b ≠ 0 := by cases b <;> norm_num [coeff]
        have vb : padicValRat q (coeff b) = 0 := by
          have n2 : ¬q ∣ 2 := fun d => h2 ((Nat.dvd_prime Nat.prime_two).mp d
              |>.resolve_left hp.ne_one)
          have n41 : ¬q ∣ 41 := fun d => h41 ((Nat.dvd_prime (by decide : Nat.Prime 41)).mp
              d |>.resolve_left hp.ne_one)
          have v2 : padicValRat q 2 = 0 := val_natCast_eq_zero' n2
          have v41 : padicValRat q 41 = 0 := val_natCast_eq_zero' n41
          cases b
          · change padicValRat q (-82) = 0
            rw [padicValRat.neg, show (82 : ℚ) = 2 * 41 by norm_num, padicValRat.mul (by
                norm_num) (by norm_num), v2, v41]
            rfl
          · change padicValRat q 328 = 0
            rw [show (328 : ℚ) = 2 ^ 3 * 41 by norm_num, padicValRat.mul (by norm_num) (by
                norm_num), padicValRat.pow, v2, v41]
            norm_num
        have hs := congrArg (padicValRat q) eq
        rw [padicValRat.pow, padicValRat.mul hx hd] at hs
        have sq : x ^ 2 ≠ 0 := pow_ne_zero _ hx
        by_cases z : padicValRat q x = 0
        · rw [z]; exact Even.zero
        · have ne : padicValRat q (x ^ 2) ≠ padicValRat q (coeff b) := by
            rw [padicValRat.pow, vb]; omega
          rw [padicValRat.add_eq_min hd sq b0 ne, padicValRat.pow, vb] at hs
          rw [Int.even_iff]; omega
      have hclass := isSqClass_canonRep (by decide : Nat.Prime 41) (by decide) hx support
      let d := canonRep 41 x
      refine ⟨d, ?_, by simpa [delta, hx, d] using hclass⟩
      have u := vparity_le_one 2 x; have v := vparity_le_one 41 x
      by_cases pos : 0 < x
      · cases b <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.mp u with u|u <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v with v|v <;> simp [d, reps,
              canonRep, sgn, pos, u, v]
      · have neg : x < 0 := lt_of_le_of_ne (le_of_not_gt pos) hx
        cases b
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp u with u|u <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp v with v|v <;> simp [d, reps,
                canonRep, sgn, pos, u, v]
        · change y ^ 2 = x ^ 3 + 328 * x at e
          nlinarith [sq_nonneg y, mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg x)]
private lemma pointAt (b : Bool) (x y : ℚ) (h : y ^ 2 = x ^ 3 + coeff b * x) : (E
    b).toAffine.Nonsingular x y :=
  equation_iff_nonsingular.mp (by simpa [Affine.equation_iff] using h)
private lemma allReps (b : Bool) : ∀ d ∈ reps b, ∃ P : G b, IsSqClass (d : ℚ) (delta b P) := by
  cases b
  · intro d hd
    simp only [reps, Finset.mem_insert, Finset.mem_singleton, ite_false, Bool.false_eq_true] at hd
    rcases hd with e|e|e|e|e|e|e|e <;> subst d
    · exact ⟨Point.some 0 0 (pointAt _ _ _ (by norm_num)), 1, one_ne_zero, by norm_num
        [delta, coeff]⟩
    · exact ⟨Point.some (-41 / 9) (451 / 27) (pointAt _ _ _ (by norm_num [coeff])), 1 / 3,
        by norm_num, by norm_num [delta]⟩
    · exact ⟨Point.some (-8) 12 (pointAt _ _ _ (by norm_num [coeff])), 2, by norm_num, by
        norm_num [delta]⟩
    · exact ⟨Point.some (-9) 3 (pointAt _ _ _ (by norm_num [coeff])), 3, by norm_num, by
        norm_num [delta]⟩
    · exact ⟨0, 1, one_ne_zero, by norm_num [delta]⟩
    · exact ⟨Point.some 18 66 (pointAt _ _ _ (by norm_num [coeff])), 3, by norm_num, by
        norm_num [delta]⟩
    · exact ⟨Point.some (41 / 4) (123 / 8) (pointAt _ _ _ (by norm_num [coeff])), 1 / 2, by
        norm_num, by norm_num [delta]⟩
    · exact ⟨Point.some 82 738 (pointAt _ _ _ (by norm_num [coeff])), 1, one_ne_zero, by
        norm_num [delta]⟩
  · intro d hd; simp only [reps, Finset.mem_insert, Finset.mem_singleton, ite_true] at hd
    rcases hd with e|e|e|e <;> subst d
    · exact ⟨0, 1, one_ne_zero, by norm_num [delta]⟩
    · exact ⟨Point.some 8 56 (pointAt _ _ _ (by norm_num [coeff])), 2, by norm_num, by
        norm_num [delta]⟩
    · exact ⟨Point.some 41 287 (pointAt _ _ _ (by norm_num [coeff])), 1, one_ne_zero, by
        norm_num [delta]⟩
    · exact ⟨Point.some 0 0 (pointAt _ _ _ (by norm_num)), 2, by norm_num, by norm_num
        [delta, coeff]⟩

private lemma unitCoeff (b : Bool) : coeff b ≠ 0 := by cases b <;> norm_num [coeff]
private lemma deltaNZ (b : Bool) (P : G b) : delta b P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h => by_cases hx : x = 0 <;> simp [delta, hx, unitCoeff]
private lemma δneg (b : Bool) (P : G b) : delta b (-P) = delta b P := by cases P <;> rfl
private lemma xyEq {b : Bool} {x y : ℚ} (h : (E b).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + coeff b * x := by
  simpa [Affine.equation_iff] using h.1
private lemma dprod {b : Bool} (P Q : G b) : ∃ w : ℚ, delta b P * delta b Q * delta b (P +
    Q) = w ^ 2 := by
  cases P with
  | zero => exact ⟨delta b Q, by change 1 * _ * delta b (0 + Q) = _; rw [zero_add]; ring⟩
  | some x y hP => cases Q with
    | zero =>
      refine ⟨delta b (Point.some x y hP), ?_⟩
      change _ * 1 * delta b (Point.some x y hP + 0) = _; rw [add_zero]; ring
    | some z w hQ =>
      let V := (E b).toAffine
      have ny (s t : ℚ) : V.negY s t = -t := by simp [V, Affine.negY]
      by_cases v : x = z ∧ y = -w
      · rw [Point.add_of_Y_eq v.1 (by rw [ny]; exact v.2)]
        exact ⟨delta b (Point.some x y hP), by simp only [delta, v.1]; ring⟩
      · have h := fun (e : x = z ∧ y = V.negY z w) => v ⟨e.1, (ny z w) ▸ e.2⟩
        let m := V.slope x z y w; let c := y - m * x; let X := m ^ 2 - x - z
        have ey := xyEq hP; have ew := xyEq hQ
        have line : m * (x - z) = y - w := by
          by_cases e : x = z
          · subst z; have sy : y = w := by
              have := sq_eq_sq_iff_eq_or_eq_neg.mp (ey.trans ew.symm)
              exact this.resolve_right (fun hy => v ⟨rfl, hy⟩)
            rw [sub_self, sy, sub_self, mul_zero]
          · dsimp only [m]; rw [Affine.slope_of_X_ne e, div_mul_cancel₀ _ (sub_ne_zero.mpr e)]
        have sum : x * z + z * X + X * x = coeff b - 2 * m * c := by
          by_cases e : x = z
          · subst z
            have sy : y = w := (sq_eq_sq_iff_eq_or_eq_neg.mp (ey.trans
                ew.symm)).resolve_right (fun hy => v ⟨rfl, hy⟩)
            subst w
            have ne : y ≠ -y := fun hy => v ⟨rfl, hy⟩
            have den : y- -y ≠ 0 := sub_ne_zero.mpr ne
            have mm : m * (y- -y) = 3 * x ^ 2 + coeff b := by
              dsimp only [m]
              rw [Affine.slope_of_Y_ne rfl (by rwa [ny]), ny, div_mul_cancel₀ _ den]
              dsimp [V]
              ring
            unfold X c; linear_combination mm
          · apply (mul_left_cancel₀ (sub_ne_zero.mpr e)); unfold X c
            linear_combination ey - ew + (-(x - z) * m + y + w) * line
        have pr : x * z * X = c ^ 2 := by
          unfold c at sum ⊢; unfold X at sum ⊢; linear_combination -ey + x * sum
        have ex : V.addX x z m = X := by dsimp [V, Affine.addX, X]; ring
        rw [Point.add_some h]
        simp only [delta]
        change ∃ W : ℚ, (if x = 0 then coeff b else x) * (if z = 0 then coeff b else z) *
            (if V.addX x z m = 0 then coeff b else V.addX x z m) = W ^ 2
        rw [ex]; by_cases hx : x = 0
        · have hz : z ≠ 0 := by
            intro hz; have e1 : y = 0 := by
              apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp; simpa [hx] using ey
            have e2 : w = 0 := by
              apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp; simpa [hz] using ew
            exact v ⟨hx.trans hz.symm, by simp [e1, e2]⟩
          have ec : c = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by rw [←pr, hx,
              zero_mul, zero_mul])
          have zz : z * X = coeff b := by simpa [hx, ec] using sum
          have hX : X ≠ 0 := by intro e; rw [e, mul_zero] at zz; exact unitCoeff b zz.symm
          refine ⟨coeff b, ?_⟩
          simp only [ite_eq_left hx, ite_eq_right hz, ite_eq_right hX]
          rw [mul_assoc, zz, pow_two]
        · by_cases hz : z = 0
          · have ec : c = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by rw [←pr, hz,
              mul_zero, zero_mul])
            have zz : X * x = coeff b := by simpa [hz, ec] using sum
            have hX : X ≠ 0 := by intro e; rw [e, zero_mul] at zz; exact unitCoeff b zz.symm
            refine ⟨coeff b, ?_⟩
            simp only [ite_eq_right hx, ite_eq_left hz, ite_eq_right hX]
            linear_combination coeff b * zz
          · by_cases hX : X = 0
            · have ec : c = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by rw [←pr, hX,
                mul_zero])
              have zz : x * z = coeff b := by simpa [hX, ec] using sum
              exact ⟨coeff b, by rw [ite_eq_right hx, ite_eq_right hz, ite_eq_left hX, zz, pow_two]⟩
            · exact ⟨c, by simpa [hx, hz, hX] using pr⟩

private abbrev s (b : Bool) : ℚ := if b then 2 else 1
private lemma sn (b : Bool) : s b ≠ 0 := by cases b <;> norm_num [s]
private lemma cNext (b : Bool) : coeff (!b) = -4 * coeff b / (s b) ^ 4 := by
  cases b <;> norm_num [s, coeff]
private def fx (b : Bool) (x : ℚ) := (x + coeff b / x) / (s b) ^ 2
private def fy (b : Bool) (x y : ℚ) := y * (1 - coeff b / x ^ 2) / (s b) ^ 3
private lemma im {b : Bool} {x y : ℚ} (h : (E b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    (E (!b)).toAffine.Nonsingular (fx b x) (fy b x y) := by
  apply pointAt
  unfold fx fy
  rw [mul_div_assoc, div_pow, mul_pow, xyEq h, cNext]
  field_simp [hx, sn]
  ring
private def iso (b : Bool) : G b → G (!b)
  | .zero => 0
  | .some x y h => if hx : x = 0 then 0 else Point.some (fx b x) (fy b x y) (im h hx)
private lemma isoSquare (b : Bool) (P : G b) : IsSquare (delta (!b) (iso b P)) := by
  cases P with
  | zero => exact ⟨1, by change (1 : ℚ) = 1 * 1; norm_num⟩
  | some x y h =>
    by_cases hx : x = 0
    · simp [iso, hx, delta]
    · have ey := xyEq h; have hy := noY ey hx
      have e : fx b x = (y / (s b * x)) ^ 2 := by
        unfold fx; field_simp [sn, hx]; linear_combination -ey
      have fn : fx b x ≠ 0 := e ▸ pow_ne_zero _ (div_ne_zero hy (mul_ne_zero (sn _) hx))
      rw [iso, dite_eq_right hx]
      change IsSquare (if fx b x = 0 then coeff (!b) else fx b x)
      rw [ite_eq_right fn, e]
      exact IsSquare.sq _
private lemma fromSquare (b : Bool) (P : G (!b)) (hs : IsSquare (delta (!b) P)) : ∃ R : G
    b, iso b R = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some X Y h =>
    have yy := xyEq h
    by_cases hX : X = 0
    · have hb := hs; simp only [delta, ite_eq_left hX] at hb
      cases b <;> norm_num [coeff] at hb
    · obtain ⟨t, ht⟩ := hs; simp only [delta, ite_eq_right hX] at ht
      have tn : t ≠ 0 := by intro k; apply hX; rw [ht, k, mul_zero]
      let d := s b; let U := d ^ 2 * (X + Y / t) / 2; let V := t * d * U
      have dn : d ≠ 0 := sn _; have bn := unitCoeff b
      have YY : Y ^ 2 = X ^ 3 + (-4 * coeff b / d ^ 4) * X := by rwa [cNext] at yy
      have prod : U ^ 2 - d ^ 2 * X * U + coeff b = 0 := by
        have t2 : t ^ 2 = X := by rw [ht, pow_two]
        unfold U; field_simp [tn]; field_simp [dn] at YY
        linear_combination YY + (4 * coeff b - d ^ 4 * X ^ 2) * t2
      have un : U ≠ 0 := by intro e; rw [e] at prod; exact bn (by simpa using prod)
      have curveEq : V ^ 2 = U ^ 3 + coeff b * U := by
        unfold V
        rw [mul_pow, mul_pow, show t ^ 2 = X by rw [ht, pow_two]]
        linear_combination -U * prod
      have ratio : coeff b / U = d ^ 2 * X - U := (div_eq_iff un).mpr (by linear_combination prod)
      refine ⟨Point.some _ _ (pointAt b U V curveEq), ?_⟩
      simp only [iso, dite_eq_right un, Point.some.injEq]; constructor
      · change (U + coeff b / U) / d ^ 2 = X
        apply (div_eq_iff (pow_ne_zero _ dn)).mpr
        rw [ratio]
        ring
      · have eqht : t * (2 * U - d ^ 2 * X) = d ^ 2 * Y := by unfold U; field_simp [tn]; ring
        calc
          fy b U V = t * (U - coeff b / U) / d ^ 2 := by
            unfold fy V; change _ / (d ^ 3) = _; field_simp [un, dn]
          _ = Y := by
            rw [ratio]; apply (div_eq_iff (pow_ne_zero _ dn)).mpr; linear_combination eqht
private def composite : (b : Bool) → G b → G b
  | false => iso true ∘ iso false
  | true => iso false ∘ iso true
private lemma comp (b : Bool) (P : G b) : composite b P = 2 • P := by
  cases P with
  | zero => cases b <;> change 0 = 2 • (0:_); all_goals simp
  | some x y h =>
    have yy := xyEq h; let V := (E b).toAffine
    have negy : V.negY x y = -y := by simp [V, Affine.negY]
    by_cases hx : x = 0
    · have hy : y = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simpa [hx] using yy)
      rw [two_nsmul, Point.add_of_Y_eq rfl (by rw [negy, hy, neg_zero])]
      cases b <;> simp [composite, iso, hx]
    · have yn := noY yy hx; have n : y ≠ V.negY x y := by rw [negy]; intro e; apply yn; linarith
      have muv : V.slope x x y y = (3 * x ^ 2 + coeff b) / (2 * y) := by
        rw [Affine.slope_of_Y_ne rfl n, negy]; dsimp [V]; congr 1 <;> ring
      have fxv : fx b x = y ^ 2 / ((s b) ^ 2 * x ^ 2) := by
        unfold fx; field_simp [sn, hx]; linear_combination -yy
      have fn : fx b x ≠ 0 := fxv ▸ div_ne_zero (pow_ne_zero 2 yn) (mul_ne_zero
          (pow_ne_zero _ (sn b)) (pow_ne_zero _ hx))
      have den : x ^ 2 + coeff b ≠ 0 := by
        intro e
        apply yn
        apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        linear_combination yy + x * e
      rw [two_nsmul, Point.add_self_of_Y_ne n]
      cases b <;> simp only [composite, Function.comp_apply, iso, dite_eq_right hx,
          dite_eq_right fn, Point.some.injEq]
      all_goals constructor
      all_goals simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, muv, fx, fy]
      all_goals dsimp [coeff, s] at *
      all_goals (field_simp [hx, yn, den]; ring_nf; simp only [show y ^ 3 = y * (y ^ 2) by
          ring, show y ^ 4 = (y ^ 2) ^ 2 by ring, yy]; ring)

private abbrev T (b : Bool) : G b := Point.some 0 0 (pointAt b 0 0 (by norm_num))
private abbrev R : G true := Point.some 8 56 (pointAt true 8 56 (by norm_num [coeff]))
private abbrev dual : G true → G false := iso true
private abbrev C : G false := dual R
private lemma transT (P : G true) : iso true (P + T true) = iso true P := by
  cases P with
  | zero => change iso true (0 + T true) = 0; rw [zero_add]; norm_num [iso, T]
  | some x y h =>
    by_cases hx : x = 0
    · obtain rfl : y = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simpa [hx] using xyEq h)
      subst x; rw [Point.add_of_Y_eq rfl (by norm_num [Affine.negY])]; simp [iso]
    · let m := (E true).toAffine.slope x 0 y 0
      have slope : m = y / x := by simp [m, Affine.slope_of_X_ne hx]
      have yy : y ^ 2 = x ^ 3 + 328 * x := xyEq h
      have ex : (E true).toAffine.addX x 0 m = 328 / x := by
        rw [slope]; dsimp [Affine.addX]; field_simp [hx]; linear_combination yy
      have ey : (E true).toAffine.addY x 0 y m = -328 * y / x ^ 2 := by
        rw [Affine.addY, Affine.negAddY, ex, slope]; dsimp [Affine.negY]; field_simp [hx]; ring
      have hn : 328 / x ≠ 0 := div_ne_zero (by norm_num) hx
      rw [Point.add_of_X_ne hx]; simp only [iso, dite_eq_right hx]
      split_ifs with hz
      · exact (hn (ex ▸ hz)).elim
      simp only [Point.some.injEq]
      rw [ex, ey]
      constructor <;> dsimp [fx, fy, coeff, s] <;> field_simp [hx] <;> ring
private lemma plusR (P : G true) : (iso true (P + R)).xRep = (dual P + C).xRep := by
  cases P with
  | zero => change (iso true (0 + R)).xRep = (0 + C).xRep; rw [zero_add, zero_add]
  | some x y h =>
    have yy : y ^ 2 = x ^ 3 + 328 * x := xyEq h
    by_cases h0 : x = 0
    · obtain rfl : y = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simpa [h0] using yy)
      subst x; rw [add_comm, transT]; change C.xRep = (0 + C).xRep; rw [zero_add]
    · by_cases h8 : x = 8
      · subst x; have yh : y = 56 ∨ y = -56 := by
          apply sq_eq_sq_iff_eq_or_eq_neg.mp; norm_num at yy ⊢; exact yy
        rcases yh with rfl|rfl <;> norm_num [R, C, dual, iso, Point.add_def, Point.add,
            Point.xRep, Affine.slope, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
            fx, fy, coeff, s]
      · by_cases h41 : x = 41
        · subst x; have yh : y = 287 ∨ y = -287 := by
            apply sq_eq_sq_iff_eq_or_eq_neg.mp; norm_num at yy ⊢; exact yy
          rcases yh with rfl|rfl <;> norm_num [R, C, dual, iso, Point.add_def, Point.add,
              Point.xRep, Affine.slope, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY,
              fx, fy, coeff, s]
        · let z := fx true x; let w := fy true x y
          let m := (y - 56) / (x - 8); let a := m ^ 2 - x - 8
          have diff : z ≠ 49 / 4 := by
            intro eq; dsimp [z, fx, s, coeff] at eq; field_simp [h0] at eq
            apply mul_ne_zero (sub_ne_zero.mpr h8) (sub_ne_zero.mpr h41)
            linear_combination eq / 4
          have us : (E true).toAffine.slope x 8 y 56 = m := Affine.slope_of_X_ne h8
          have ux : (E true).toAffine.addX x 8 ((E true).toAffine.slope x 8 y 56) = a := by
            rw [us]; dsimp [a, Affine.addX]; ring
          have an : a ≠ 0 := by
            intro az; dsimp [a, m] at az; field_simp [sub_ne_zero.mpr h8] at az
            have v : (8 * y - 56 * x) ^ 2 = 0 := by
              linear_combination 8 * x * az - (8 * x - 64) * yy
            have e : y = 7 * x := by
              have eq := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp v; linarith
            rw [e] at yy
            apply mul_ne_zero h0 (mul_ne_zero (sub_ne_zero.mpr h8) (sub_ne_zero.mpr h41))
            linear_combination -yy
          have ch : (E false).toAffine.Nonsingular (49 / 4) (-231 / 8) := pointAt _ _ _ (by
              norm_num [coeff])
          have cc : C = Point.some _ _ ch := by norm_num [C, R, iso, fx, fy, s, coeff]
          rw [Point.add_of_X_ne h8, cc]
          simp only [iso, dite_eq_right h0, dite_eq_right (fun e => an (ux ▸ e))]
          rw [Point.add_of_X_ne diff, Point.xRep_some, Point.xRep_some, ux]
          have ss := Affine.slope_of_X_ne (W := (E false).toAffine) (y₁ := w) (y₂ := -231 / 8) diff
          change ![fx true a, 1] = ![(E false).toAffine.addX z (49 / 4) ((E
              false).toAffine.slope z (49 / 4) w (-231 / 8)), 1]
          rw [ss]; congr 2
          simp only [Affine.addX, fx, coeff, s, ite_true, zero_mul, add_zero, sub_zero]
          change (a + 328 / a) / 4 = ((w - (-231 / 8)) / (z - 49 / 4)) ^ 2 - z - 49 / 4
          have raw : a * (x - 8) ^ 2 = (y - 56) ^ 2 - (x + 8) * (x - 8) ^ 2 := by
            unfold a m; field_simp [sub_ne_zero.mpr h8]; ring
          have pol : (y - 56) ^ 2 - (x + 8) * (x - 8) ^ 2 =
              8 * x ^ 2 + 392 * x + 2624 - 112 * y := by
            linear_combination yy
          let U := 8 * x ^ 2 + 392 * x + 2624 - 112 * y
          have ar : a = U / (x - 8) ^ 2 := (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr
              h8))).mpr (raw.trans pol)
          have un : U ≠ 0 := by intro e; apply an; rw [ar, e, zero_div]
          have Z : z - 49 / 4 = (x - 8) * (x - 41) / (4 * x) := by
            unfold z fx; dsimp [coeff, s]; field_simp [h0]; ring
          rw [Z, ar]
          dsimp [w, z, fx, fy, s, coeff]
          field_simp [sub_ne_zero.mpr h8, sub_ne_zero.mpr h41, h0, un]
          unfold U; ring_nf; simp only [show y ^ 3 = y * y ^ 2 by ring, yy]; ring

private abbrev D (A : Type*) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom (α :=
    A) 2).range
private abbrev V := G false ⧸ D (G false)
private abbrev mkV (P : G false) : V := QuotientAddGroup.mk P
private lemma zeroV (P : G false) : mkV P = 0 ↔ ∃ Q : G false, (2 : ℕ) • Q = P :=
    QuotientAddGroup.eq_zero_iff P
private lemma tw (p : V) : (2 : ℕ) • p = 0 := by
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective (D (G false)) p
  rw [←map_nsmul]; exact (zeroV _).mpr ⟨_, rfl⟩
private lemma negV (p : V) : -p = p := by
  have h := tw p; rw [two_nsmul] at h; exact neg_eq_of_add_eq_zero_right h
private lemma sumZero (b : Bool) (P Q : G b) (h : IsSqClass (delta b P) (delta b Q)) :
    IsSquare (delta b (P + Q)) := by
  obtain ⟨r, hr, e⟩ := h; obtain ⟨w, hw⟩ := dprod P Q
  refine ⟨w / (delta b P * r), ?_⟩
  field_simp [deltaNZ, hr]
  rw [e] at hw
  linear_combination hw
private lemma correction (Q : G true) : mkV (dual Q) = 0 ∨ mkV (dual Q) = mkV C := by
  -- A square abscissa lifts through the first isogeny; adding the rational kernel point changes
  -- the squareclass by 82 without changing the image of the second isogeny.
  have sc (S : G true) (h : IsSquare (delta true S)) : mkV (dual S) = 0 := by
    obtain ⟨P, rfl⟩ := fromSquare false S h; exact (zeroV _).mpr ⟨P, (comp false P).symm⟩
  have sc82 (S : G true) (h : IsSqClass 82 (delta true S)) : mkV (dual S) = 0 := by
    have t82 : IsSqClass 82 (delta true (T true)) := ⟨2, by norm_num, by norm_num [T, delta, coeff]⟩
    have hr := isSqClass_trans (isSqClass_symm (by norm_num) h) t82
    have x := sc (S + T true) (sumZero true S _ hr)
    exact (congrArg mkV (transT S)).symm.trans x
  obtain ⟨v, mem, cl⟩ := edelta Q
  simp only [reps, ite_true, Finset.mem_insert, Finset.mem_singleton] at mem
  have lifted (S : G true) (hs : IsSqClass 1 (delta true S)) : IsSquare (delta true S) := by
    obtain ⟨t, _, e⟩ := hs; exact ⟨t, by rw [e, one_mul, pow_two]⟩
  rcases mem with rfl|rfl|rfl|rfl
  · exact Or.inl (sc Q (lifted _ cl))
  · right
    have r2 : IsSqClass 2 (delta true R) := ⟨2, by norm_num, by norm_num [delta, R]⟩
    have sQ := sc (Q + R) (sumZero true Q R (isSqClass_trans (isSqClass_symm (by norm_num) cl) r2))
    change mkV (iso true (Q + R)) = 0 at sQ
    have e := Point.xRep_eq_xRep_iff.mp (plusR Q)
    rcases e with e|e <;> rw [e] at sQ
    all_goals simp only [mkV, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, neg_eq_zero] at sQ
    all_goals exact (eq_neg_of_add_eq_zero_left sQ).trans (negV _)
  · right
    obtain ⟨d, hd, eq⟩ := cl; have dR : delta true R = 8 := by norm_num [delta, R]
    obtain ⟨m, hm⟩ := dprod Q R; rw [eq, dR] at hm
    have mn : m ≠ 0 := by
      intro zero
      rw [zero, zero_pow (by decide)] at hm
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) (by
          norm_num)) (deltaNZ true _)) hm
    have cls : IsSqClass 82 (delta true (Q + R)) := by
      refine ⟨m / (164 * d), div_ne_zero mn (mul_ne_zero (by norm_num) hd), ?_⟩
      field_simp [hd]
      linear_combination 82 * hm
    have sQ := sc82 _ cls
    change mkV (iso true (Q + R)) = 0 at sQ
    rcases Point.xRep_eq_xRep_iff.mp (plusR Q) with e|e <;> rw [e] at sQ
    all_goals simp only [mkV, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, neg_eq_zero] at sQ
    all_goals exact (eq_neg_of_add_eq_zero_left sQ).trans (negV _)
  · exact Or.inl (sc82 Q cl)

private lemma cNonzero : mkV C ≠ 0 := by
  intro h; obtain ⟨P, hP⟩ := (zeroV C).mp h
  let S := iso false P
  have eq : dual S = C := (comp false P).trans hP
  have sq : IsSquare (delta true S) := isoSquare false P
  have cx : C.xc = 49 / 4 := by norm_num [C, R, dual, iso, Point.xc, fx, fy, s, coeff]
  have val := (congrArg Point.xc eq).trans cx
  change (dual S).xc = 49 / 4 at val
  cases hS : S with
  | zero => rw [hS] at val; norm_num [dual, iso, Point.xc] at val
  | some x y h =>
    rw [hS] at val sq; by_cases hx : x = 0
    · norm_num [dual, iso, hx, Point.xc] at val
    · simp only [dual, iso, dite_eq_right hx, Point.xc_some] at val
      simp only [delta, ite_eq_right hx] at sq
      change (x + 328 / x) / 4 = 49 / 4 at val; field_simp [hx] at val
      have r : (x - 8) * (x - 41) = 0 := by linear_combination val
      rcases mul_eq_zero.mp r with e|e <;> rw [sub_eq_zero.mp e] at sq <;> norm_num at sq
private lemma sumSquares {b : Bool} (P Q : G b) (hs : IsSquare (delta b (P - Q))) :
    IsSquare (delta b P * delta b Q) := by
  obtain ⟨z, hz⟩ := hs
  have zn : z ≠ 0 := by
    intro e; rw [e, zero_mul] at hz; exact deltaNZ b _ hz
  obtain ⟨w, hw⟩ := dprod P (-Q); rw [δneg, ←sub_eq_add_neg, hz] at hw
  exact ⟨w / z, by field_simp [zn]; linear_combination hw⟩
private abbrev A₀ : G false := Point.some (-9) 3 (pointAt _ _ _ (by norm_num [coeff]))
private abbrev B₀ : G false := Point.some (-8) 12 (pointAt _ _ _ (by norm_num [coeff]))
private def base (i : Fin 8) : G false := ![0, T false, A₀, T false + A₀, B₀, T false + B₀,
    A₀ + B₀, T false + A₀ + B₀] i
private def sec (i : Fin 8 × Fin 2) : G false := base i.1 + i.2.val • C
private def ds : Fin 8 → ℤ := ![1, -82, -1, 82, -2, 41, 2, -41]
private lemma secClass (i : Fin 8) (j : Fin 2) : IsSqClass ((ds i : ℤ) : ℚ) (delta false
    (sec (i, j))) := by
  fin_cases i <;> fin_cases j
  · refine ⟨(1 / 1 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(7 / 2 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(1 / 1 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(2 / 7 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(3 / 1 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(1 / 1 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(1 / 3 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(1 / 1 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(2 / 1 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(8 / 27 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(1 / 2 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(27 / 8 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(7 / 1 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(15 / 7 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(1 / 7 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
  · refine ⟨(7 / 15 : ℚ), by norm_num, ?_⟩
    norm_num [delta, sec, base, ds, T, R, C, dual, A₀, B₀, one_nsmul, zero_nsmul, iso,
        Point.add_def, Point.add, Point.xRep, Affine.slope, Affine.addX, Affine.addY,
        Affine.negAddY, Affine.negY, fx, fy, coeff, s]
private lemma distinct {i j : Fin 8} (h : IsSquare ((ds i : ℚ) * (ds j : ℚ))) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [ds] at h
private lemma surSec : Function.Surjective (fun i => mkV (sec i)) := by
  intro v; obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective (D (G false)) v
  obtain ⟨d, hd, hP⟩ := edelta P
  have all : ∀ d ∈ reps false, ∃ i, ds i = d := by decide +kernel
  obtain ⟨i, rfl⟩ := all _ hd
  have dn : ((ds i : ℤ) : ℚ) ≠ 0 := (by decide +kernel : ∀ i, ((ds i : ℤ) : ℚ) ≠ 0) i
  have rep := secClass i 0
  change IsSqClass _ (delta false (base i + 0 • C)) at rep
  rw [zero_nsmul, add_zero] at rep
  have rel : IsSqClass (delta false P) (delta false (-(base i))) := by
    rw [δneg]; exact isSqClass_trans (isSqClass_symm dn hP) rep
  have root := sumZero false P (-(base i)) rel
  obtain ⟨Q, hQ⟩ := fromSquare true (P - base i) root
  have ec := congrArg mkV hQ; change mkV (dual Q) = mkV (P - base i) at ec
  rcases correction Q with e|e
  · refine ⟨(i, 0), ?_⟩; change mkV (base i + 0 • C) = mkV P
    rw [zero_nsmul, add_zero]; have eq := ec.symm.trans e
    change (QuotientAddGroup.mk' (D (G false))) (P - base i) = 0 at eq
    rw [map_sub, sub_eq_zero] at eq; exact eq.symm
  · refine ⟨(i, 1), ?_⟩; change mkV (base i + 1 • C) = mkV P
    rw [one_nsmul]; have eq := ec.symm.trans e
    change (QuotientAddGroup.mk' (D (G false))) (P - base i) = mkV C at eq
    rw [map_sub] at eq; change mkV P - mkV (base i) = _ at eq
    change (QuotientAddGroup.mk' (D (G false))) (base i + C) = _
    rw [map_add]
    change mkV (base i) + mkV C = mkV P
    rw [←eq]
    abel
private lemma injSec : Function.Injective (fun i => mkV (sec i)) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ eq
  have E : mkV (sec (i, j) - sec (k, l)) = 0 := by
    change (QuotientAddGroup.mk' (D (G false))) (_ - _) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr eq
  obtain ⟨S, hS⟩ := (zeroV _).mp E
  have hm := (comp false S).trans hS
  have sq : IsSquare (delta false (sec (i, j) - sec (k, l))) := hm ▸ isoSquare true (iso false S)
  obtain ⟨r, hr⟩ := sumSquares _ _ sq
  obtain ⟨u, hu, eu⟩ := secClass i j; obtain ⟨w, hw, ew⟩ := secClass k l
  rw [eu, ew] at hr
  have h1 : i = k := distinct ⟨r / (u * w), by field_simp [hu, hw]; linear_combination hr⟩
  subst k; congr 1; fin_cases j <;> fin_cases l <;> first | rfl | exfalso
  all_goals apply cNonzero; simpa [sec, mkV, QuotientAddGroup.mk_add] using eq

private abbrev K₂ (A : Type*) [AddCommGroup A] := {x : A // (2 : ℕ) • x = 0}
private lemma kcard : Nat.card (K₂ (G false)) = 2 := by
  let twoPts (n : Bool) : K₂ (G false) := if n then ⟨T false, by rw [two_nsmul,
      Point.add_of_Y_eq rfl (by norm_num [Affine.negY])]⟩ else ⟨0, by simp⟩
  have bi : Function.Bijective twoPts := by
    constructor
    · intro i j h
      cases i <;> cases j <;> first | rfl | exact False.elim (by
        have e := congrArg Subtype.val h; cases e)
    · rintro ⟨P, h⟩; cases P with
      | zero => exact ⟨false, rfl⟩
      | some x y k =>
        have hy : y = 0 := by
          by_contra hn
          have ne : y ≠ (E false).toAffine.negY x y := by
            simp only [Affine.negY, zero_mul, sub_zero, ne_eq]; intro e; apply hn; linarith
          rw [two_nsmul, Point.add_self_of_Y_ne ne] at h; exact Point.some_ne_zero _ h
        have hx : x = 0 := by by_contra hn; exact noY (xyEq k) hn hy
        subst x; subst y; exact ⟨true, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective twoPts bi).symm).trans (by simp)
private lemma modIndex (n : ℕ) : (D (Fin n → ℤ)).index = 2 ^ n := by
  let g : (Fin n → ℤ) →+ (Fin n → ZMod 2) := {
    toFun := fun x i => x i
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp }
  have sur : Function.Surjective g := fun x => ⟨fun i => ((x i).val : ℤ), by ext i; simp [g]⟩
  have e : D (Fin n → ℤ) = g.ker := by
    ext x; change (∃ y, (2 : ℕ) • y = x) ↔ g x = 0
    constructor
    · rintro ⟨y, rfl⟩; ext i; change (((2 : ℕ) • y i : ℤ) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ⟨y i, by simp⟩
    · intro h
      have v (i : Fin n) : (2 : ℤ) ∣ x i := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun h i)
      refine ⟨fun i => (x i) / 2, funext fun i => ?_⟩
      change 2 • ((x i) / 2) = x i; rw [nsmul_eq_mul]; exact Int.mul_ediv_cancel' (v i)
  rw [e, AddSubgroup.index_ker, g.range_eq_top_of_surjective sur, Nat.card_congr
      AddSubgroup.topEquiv.toEquiv]
  simp
private lemma rankFromIndex (A : Type) [AddCommGroup A] [AddGroup.FG A]
    (idx : (D A).index = 16) (tors : Nat.card (K₂ A) = 2) : Module.rank ℤ A = 3 := by
  classical
  obtain ⟨n, ι, fi, p, hp, d, ⟨g⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let T := (i : ι) → ZMod (p i ^ d i)
  let ne (i : ι) : NeZero (p i ^ d i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let Z := Fin n → ℤ
  let e : A ≃+ Z × T := g.trans (Finsupp.addEquivFunOnFinite.prodCongr (DirectSum.addEquivProd _))
  let f : T →+ T := nsmulAddMonoidHom 2
  have ei : (D T).index = Nat.card f.ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
    exact (AddSubgroup.index_mul_card f.range).trans (AddSubgroup.card_ker_mul_card_range f).symm
  have kmap : K₂ A ≃ K₂ (Z × T) := e.toEquiv.subtypeEquiv (fun x => by
    change (2 : ℕ) • x = 0 ↔ (2 : ℕ) • e x = 0; rw [←map_nsmul, AddEquiv.map_eq_zero_iff])
  have kprod : K₂ (Z × T) ≃ f.ker := {
    toFun := fun x => ⟨x.val.2, congrArg Prod.snd x.property⟩
    invFun := fun y => ⟨(0, y.val), Prod.ext (nsmul_zero ..) y.property⟩
    right_inv := fun _ => rfl
    left_inv := fun x => Subtype.ext (Prod.ext (by
      ext i; have h := congrFun (congrArg Prod.fst x.property) i
      change (2 : ℕ) • (x.val.1 i) = 0 at h; change 0 = x.val.1 i
      rw [two_nsmul] at h; omega) rfl) }
  have et : Nat.card f.ker = 2 := (Nat.card_congr (kmap.trans kprod)).symm.trans tors
  have de : (D A).map e.toAddMonoidHom = (D Z).prod (D T) := by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨⟨(e a).1, by simp [map_nsmul]⟩, ⟨(e a).2, by simp [map_nsmul]⟩⟩
    · rintro ⟨⟨u, eu⟩, ⟨v, ev⟩⟩; refine ⟨2 • e.symm (u, v), ⟨_, rfl⟩, ?_⟩
      change e (2 • e.symm (u, v)) = x; rw [map_nsmul, e.apply_symm_apply]; exact Prod.ext eu ev
  have ix := AddSubgroup.index_map_equiv (D A) e
  change ((D A).map e.toAddMonoidHom).index = (D A).index at ix
  rw [de, AddSubgroup.index_prod, modIndex, ei, et, idx] at ix
  have power : 2 ^ n = 8 := by omega
  have hn := (Nat.pow_right_injective (by decide : 1 < 2)) (show 2 ^ n = 2 ^ 3 from power)
  let fst : Z × T →ₗ[ℤ] Z := LinearMap.fst ℤ Z T
  have kt : fst.ker ≤ Submodule.torsion ℤ (Z × T) := by
    intro q h; obtain ⟨z, t⟩ := q; change z = 0 at h; subst z
    refine ⟨⟨(Nat.card T : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast
        (Nat.card_pos (α := T)).ne')⟩, ?_⟩
    apply Prod.ext
    · change (Nat.card T : ℤ) • (0 : Z) = 0; exact smul_zero _
    · change (Nat.card T : ℤ) • t = 0
      rw [natCast_zsmul]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard t)
  have eqrk := rank_quotient_eq_of_le_torsion kt
  have onto : Function.Surjective fst := fun z => ⟨(z, 0), rfl⟩
  have isoZ := fst.quotKerEquivOfSurjective onto
  rw [e.toIntLinearEquiv.rank_eq, ←eqrk, isoZ.rank_eq]; dsimp only [Z]; simp [hn]

end Billings
open Billings WeierstrassCurve Affine

/-- **Sixteen doubling classes on the Billings curve.**
On $y^2=x^3-82x$ the rational point group modulo doubles has sixteen elements. A basis
modulo doubling is $(0,0),(-9,3),(-8,12),(49/4,-231/8)$. The rational rank is three;
this does not assert that the three points of infinite order form an integral basis.
For the two-isogeny descent, use the squareclass of the abscissa, with value one at
infinity and the linear coefficient at $(0,0)$. Its squarefree representatives are
$\pm1,\pm2,\pm41,\pm82$ on the Billings curve and $1,2,41,82$ on $y^2=x^3+328x$.
The fourth basis point is the image of $(8,56)$ on this companion under the dual map.

Source: derived from the curve in the question posed as an exercise in Andrew Sutherland,
MIT 18.783 Elliptic Curves, Spring 2021, Problem Set 12, Problem 6(c), p. 10,
<https://math.mit.edu/classes/18.783/2021/ProblemSet12.pdf#page=10>. The sheet gives the
curve and its rank; the descent, representatives and basis modulo doubling are derived here. -/
public theorem sixteen_doubling_classes_on_the_billings_curve :
    let E (b : Bool) : WeierstrassCurve ℚ := ⟨0, 0, 0, if b then 328 else -82, 0⟩
    let W := E false
    let V := W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range
    (∀ b : Bool, let δ : (E b).toAffine.Point → ℚ := fun P => match P with
      | .zero => 1 | .some x _ _ => if x = 0 then (if b then 328 else -82) else x
      let reps : Finset ℤ := if b then {1, 2, 41, 82} else {-82, -41, -2, -1, 1, 2, 41, 82}
      (∀ P, ∃ d ∈ reps, ∃ t : ℚ, t ≠ 0 ∧ δ P = (d : ℚ) * t ^ 2) ∧
      ∀ d ∈ reps, ∃ P, ∃ t : ℚ, t ≠ 0 ∧ δ P = (d : ℚ) * t ^ 2) ∧
    (∃ _el : W.IsElliptic, W.mordellWeilRank = 3) ∧ Nat.card V = 16 ∧
    ∃ t : W.toAffine.Nonsingular 0 0, ∃ a : W.toAffine.Nonsingular (-9) 3,
      ∃ b : W.toAffine.Nonsingular (-8) 12, ∃ c : W.toAffine.Nonsingular (49 / 4) (-231 / 8),
      let T := Point.some 0 0 t
      let A := Point.some (-9) 3 a
      let B := Point.some (-8) 12 b
      let C := Point.some (49 / 4) (-231 / 8) c
      let v : Fin 8 → W.toAffine.Point := ![0, T, A, T + A, B, T + B, A + B, T + A + B]
      (∃ k : (E true).toAffine.Nonsingular 8 56,
        let Q := Point.some 8 56 k
        C.xc = (Q.xc + 328 / Q.xc) / 4 ∧ C.yc = Q.yc * (1 - 328 / Q.xc ^ 2) / 8) ∧
      Function.Bijective (fun i : Fin 8 × Fin 2 => (QuotientAddGroup.mk (v i.1 + i.2.val •
          C) : V)) := by
  let groupFG : AddGroup.FG (WeierstrassCurve.Projective.Point (Billings.E false)) :=
    MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilWanted.mordellWeil _
  let fg : AddGroup.FG (G false) := AddGroup.fg_of_surjective (f :=
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv (Billings.E false)).toAddMonoidHom)
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv (Billings.E false)).surjective
  have card := (Nat.card_congr (Equiv.ofBijective _ ⟨injSec, surSec⟩).symm).trans
      (by simp : Nat.card (Fin 8 × Fin 2) = 16)
  have rk := rankFromIndex (G false) card kcard
  have point := pointAt false (49 / 4) (-231 / 8) (by norm_num [coeff])
  have Cval : Billings.C = Point.some _ _ point := by
    norm_num [Billings.C, R, dual, iso, fx, fy, s, coeff]
  refine ⟨?_, ⟨ell false, (Billings.E false).mordellWeilRank_eq_rank_int.trans rk⟩, card,
    pointAt false 0 0 (by norm_num), pointAt false (-9) 3 (by norm_num [coeff]),
    pointAt false (-8) 12 (by norm_num [coeff]), point, ?_, ?_⟩
  · intro b; constructor
    · intro P; obtain ⟨d, hd, r, hr, e⟩ := edelta P
      refine ⟨d, hd, r, hr, ?_⟩; cases P <;> exact e
    · intro d mem; obtain ⟨P, r, hr, e⟩ := allReps b d mem
      refine ⟨P, r, hr, ?_⟩; cases P <;> exact e
  · exact ⟨pointAt true 8 56 (by norm_num [coeff]), by norm_num [Point.xc, Point.yc]⟩
  · have bi : Function.Bijective (fun i => mkV (sec i)) := ⟨injSec, surSec⟩
    unfold sec at bi; rw [Cval] at bi; exact bi
end MetaMathlibExt
