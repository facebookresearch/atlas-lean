/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import MathlibExt.AlgebraicGeometry.EllipticCurve.FormalGroup
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# The five-step quotient of the local point filtration

## References

* J. S. Milne, *Elliptic Curves*, second edition, Chapter II, Lemma 5.9.
-/
namespace WeierstrassCurve.Affine
open WeierstrassCurve
private abbrev sw {R : Type*} [CommRing R] (a b : R) : Affine R :=
  ⟨0, 0, 0, a, b⟩
private def coord {K : Type*} [Field K] {a b : K} (P : (sw a b).Point) (t w : K) : Prop :=
  match P with
  | .zero => t = 0 ∧ w = 0
  | .some x y _ => t * y = x ∧ w * y = 1
private lemma uniqueCoord {K : Type*} [Field K] {a b : K} {P : (sw a b).Point}
    {t w s v : K} (h : coord P t w) (h' : coord P s v) : t = s ∧ w = v := by
  cases P with
  | zero => exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  | some x y
    hy =>
    have ny : y ≠ 0 := by
      intro e; have z := h.2; rw [e, mul_zero] at z
      exact zero_ne_one z
    exact
      ⟨mul_right_cancel₀ ny (h.1.trans h'.1.symm),
        mul_right_cancel₀ ny (h.2.trans h'.2.symm)⟩
private lemma curveRel {K : Type*} [Field K] {a b x y : K}
    (h : (sw a b).Nonsingular x y) : y ^ 2 = x ^ 3 + a * x + b := by
  simpa [equation_iff, sw] using h.1
private lemma chartRel {K : Type*} [Field K] {a b t w : K} {P : (sw a b).Point}
    (h : coord P t w) : w = t ^ 3 + a * t * w ^ 2 + b * w ^ 3 := by
  cases P with
  | zero => rw [h.1, h.2]; ring
  | some x y hp =>
    have e := curveRel hp; obtain ⟨ht, hw⟩ := h
    have ny := right_ne_zero_of_mul (hw.trans_ne one_ne_zero)
    rw [(eq_div_iff ny).mpr ht, (eq_div_iff ny).mpr hw]; field_simp; linear_combination e
private lemma negCoord {K : Type*} [Field K] {a b t w : K} {P : (sw a b).Point}
    (h : coord P t w) : coord (-P) (-t) (-w) := by
  cases P with
  | zero => exact ⟨by rw [h.1, neg_zero], by rw [h.2, neg_zero]⟩
  | some x y hn =>
    rw [Point.neg_some]; change -t * (sw a b).negY x y = x ∧ -w * (sw a b).negY x y = 1
    simpa [negY, sw, coord] using h

private lemma lineProduct {K : Type*} [Field K] (x X z k l a b : K)
    (e1 : x + X + z = k ^ 2) (e2 : x * X + x * z + X * z = a - 2 * k * l)
    (e3 : x * X * z = l ^ 2 - b) :
    (k * x + l) * (k * X + l) * (k * z + l) = a * k ^ 2 * l - b * k ^ 3 + l ^ 3 ∧
      x * (k * X + l) * (k * z + l) + X * (k * x + l) * (k * z + l) +
          z * (k * x + l) * (k * X + l) =
        2 * a * k * l - 3 * b * k ^ 2 := by
  constructor
  · linear_combination k * l ^ 2 * e1 + k ^ 2 * l * e2 + k ^ 3 * e3
  · linear_combination l ^ 2 * e1 + 2 * k * l * e2 + 3 * k ^ 2 * e3

private lemma chord {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (a b x y X Y t w s v m c : K) (h1 : (sw a b).Nonsingular x y)
    (h2 : (sw a b).Nonsingular X Y) (ht : t * y = x) (hw : w * y = 1) (hs : s * Y = X)
    (hv : v * Y = 1)
    (mc :
      m * (1 - a * t * (w + v) - b * (w ^ 2 + w * v + v ^ 2)) =
        t ^ 2 + t * s + s ^ 2 + a * v ^ 2)
    (c1 : m * t + c = w) (c2 : m * s + c = v) (un : 1 + a * m ^ 2 + b * m ^ 3 ≠ 0) :
    let u := t + s + c * (2 * a * m + 3 * b * m ^ 2) / (1 + a * m ^ 2 + b * m ^ 3)
    coord (Point.some x y h1 + Point.some X Y h2 : (sw a b).Point) u (m * u - c) := by
  classical
  intro u
  have ny := right_ne_zero_of_mul (hw.trans_ne one_ne_zero)
  have nY := right_ne_zero_of_mul (hv.trans_ne one_ne_zero)
  have lin1 : m * x + c * y = 1 := by linear_combination y * c1 - m * ht + hw
  have lin2 : m * X + c * Y = 1 := by linear_combination Y * c2 - m * hs + hv
  have hcurve := curveRel h1
  let k := (sw a b).slope x X y Y
  by_cases vert : x = X ∧ y = (sw a b).negY X Y
  · have ey : y = -Y := by simpa [sw, negY] using vert.2
    have cz : c = 0 := by
      rw [vert.1, ey] at lin1
      have e : c * Y = 0 := by linear_combination (lin2 - lin1) / 2
      exact (mul_eq_zero.mp e).resolve_right nY
    have ts : t + s = 0 := by
      apply mul_right_cancel₀ nY
      rw [zero_mul, add_mul, hs, ← vert.1, ← ht, ey]; ring
    rw [Point.add_of_Y_eq vert.1 vert.2]; change u = 0 ∧ m * u - c = 0; simp [u, ts, cz]
  have slopeRel : c * k = -m := by
    by_cases ex : x = X
    · have ey := (sw a b).Y_eq_of_Y_ne h1.1 h2.1 ex (fun h => vert ⟨ex, h⟩)
      cases ex; cases ey; have st : s = t := mul_right_cancel₀ ny (hs.trans ht.symm)
      have vw : v = w := mul_right_cancel₀ ny (hv.trans hw.symm); cases st; cases vw
      have D : m * (y ^ 2 - 2 * a * x - 3 * b) = 3 * x ^ 2 + a := by
        rw [(eq_div_iff ny).mpr ht, (eq_div_iff ny).mpr hw] at mc
        field_simp [ny] at mc; linear_combination mc
      have yn : y ≠ (sw a b).negY x y := fun h => vert ⟨rfl, h⟩
      dsimp only [k]; rw [slope_of_Y_ne rfl yn]
      simp only [negY, zero_mul, add_zero, mul_zero, sub_zero]
      field_simp; apply mul_right_cancel₀ ny
      linear_combination (norm := ring_nf) (3 * x ^ 2 + a) * lin1 - D + 3 * m * hcurve
    · dsimp only [k]; rw [slope_of_X_ne ex]; field_simp [sub_ne_zero.mpr ex]
      linear_combination lin1 - lin2
  have cn : c ≠ 0 := by
    intro z; rw [z, zero_mul, eq_comm, neg_eq_zero] at slopeRel
    rw [z, slopeRel] at lin1; simp at lin1
  let z := (sw a b).addX x X k; let l := y - k * x
  have cl : c * l = 1 := by dsimp only [l]; linear_combination lin1 - x * slopeRel
  have yy : Y = k * X + l := by
    apply mul_left_cancel₀ cn
    linear_combination lin2 - X * slopeRel - cl
  let Z := k * z + l
  have ez : (sw a b).negAddY x X y k = Z := by dsimp [negAddY, Z, l, z]; ring
  have e := (sw a b).addPolynomial_slope h1.1 h2.1 vert
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at e
  have e1 : x + X + z = k ^ 2 := by dsimp [z, addX, sw]; ring
  have e2 : x * X + x * z + X * z = a - 2 * k * l := by
    have hh := congrArg Cubic.c e
    change 2 * x * k ^ 2 + (0 * x - 2 * y - 0) * k + (-0 * y + a) = _ at hh; dsimp [l]
    linear_combination -hh
  have e3 : x * X * z = l ^ 2 - b := by
    have hh := congrArg Cubic.d e
    change
      -x ^ 2 * k ^ 2 + (2 * x * y + 0 * x) * k - (y ^ 2 + 0 * y - b) = -(x * X * z) at hh
    dsimp [l]; linear_combination hh
  obtain ⟨prod, sum⟩ := lineProduct x X z k l a b e1 e2 e3
  have yy1 : k * x + l = y := by dsimp [l]; ring
  rw [yy1, ← yy] at prod sum
  change y * Y * Z = _ at prod; change x * Y * Z + X * y * Z + z * y * Y = _ at sum
  have kl : k = -m / c := (eq_div_iff cn).mpr (by rw [mul_comm, slopeRel])
  have ll : l = 1 / c := (eq_div_iff cn).mpr (by rw [mul_comm, cl])
  rw [kl, ll] at prod sum; field_simp [cn] at prod sum
  have prod' : c ^ 3 * y * Y * Z = 1 + a * m ^ 2 + b * m ^ 3 := by linear_combination prod
  have sum' :
    c ^ 2 * (x * Y * Z + X * y * Z + z * y * Y) = -(2 * a * m + 3 * b * m ^ 2) := by
    linear_combination sum
  have zrel : m * z + c * Z = 1 := by dsimp [Z]; linear_combination z * slopeRel + cl
  have first : u * (-Z) = z := by
    have L : 2 * a * m + 3 * b * m ^ 2 = -c ^ 2 * (x * Y * Z + X * y * Z + z * y * Y) :=
      by linear_combination sum'
    have clearDen (d l : K) (nz : d ≠ 0) :
      (t + s + c * l / d) * (-Z) = ((t + s) * d * (-Z) + c * l * (-Z)) / d := by
      field_simp [nz]; ring
    dsimp only [u]; rw [clearDen _ _ un, div_eq_iff un, ← prod', L, ← ht, ← hs]; ring
  rw [Point.add_some vert]
  change u * ((sw a b).addY x X y k) = z ∧ (m * u - c) * ((sw a b).addY x X y k) = 1
  rw [addY, ez]; simp only [sw, negY, zero_mul, sub_zero]
  exact ⟨first, by linear_combination m * first + zrel⟩

variable {p : ℕ} [hp : Fact p.Prime]
variable [DecidableEq ℚ_[p]]
private noncomputable abbrev localCurve (a b : ℤ_[p]) := sw (a:ℚ_[p]) (b:ℚ_[p])
private abbrev ic {a b : ℤ_[p]} (P : (localCurve a b).Point) (t w : ℤ_[p]) :=
  coord P (t : ℚ_[p]) (w : ℚ_[p])
omit [DecidableEq ℚ_[p]] in
private lemma unitRed {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra n; apply h; change x ∈ RingHom.ker PadicInt.toZMod; rw [PadicInt.ker_toZMod]
  exact n
omit [DecidableEq ℚ_[p]] in
private lemma scaledRel {a b r t w : ℤ_[p]} (nr : r ≠ 0) {P : (localCurve a b).Point}
    (h : ic P (r * t) (r ^ 3 * w)) :
    w = t ^ 3 + (a * r ^ 4) * t * w ^ 2 + (b * r ^ 6) * w ^ 3 := by
  have H := chartRel h
  have hi :
    r ^ 3 * w = (r * t) ^ 3 + a * (r * t) * (r ^ 3 * w) ^ 2 + b * (r ^ 3 * w) ^ 3 := by
    apply Subtype.ext; push_cast; simpa only [PadicInt.coe_pow, PadicInt.coe_mul] using H
  apply mul_left_cancel₀ (pow_ne_zero 3 nr); linear_combination hi
omit [DecidableEq ℚ_[p]] in
private lemma wFactor {a b r t w : ℤ_[p]} (zr : PadicInt.toZMod r = 0)
    (h : w = t ^ 3 + (a * r ^ 4) * t * w ^ 2 + (b * r ^ 6) * w ^ 3) : t ^ 3 ∣ w := by
  let d := 1 - (a * r ^ 4) * t * w - (b * r ^ 6) * w ^ 2
  have ud : IsUnit d := unitRed (by simp [d, zr])
  have eq : w * d = t ^ 3 := by dsimp [d]; linear_combination h
  have cancel : d * (ud.unit⁻¹).val = 1 :=
    (congrArg (· * (ud.unit⁻¹).val) ud.unit_spec.symm).trans ud.unit.val_inv
  exact ⟨(ud.unit⁻¹).val, by rw [← eq, mul_assoc, cancel, mul_one]⟩
private lemma localAdd {a b r t w s v : ℤ_[p]} (nr : r ≠ 0) (zr : PadicInt.toZMod r = 0)
    {P Q : (localCurve a b).Point} (hP : ic P (r * t) (r ^ 3 * w))
    (hQ : ic Q (r * s) (r ^ 3 * v)) :
    ∃ j z : ℤ_[p], ic (P + Q) (r * (t + s + r ^ 4 * j)) (r ^ 3 * z) := by
  classical
  have e1 := scaledRel nr hP; have e2 := scaledRel nr hQ
  cases P with
  |
    zero =>
    have ht : t = 0 := (mul_eq_zero.mp (PadicInt.coe_eq_zero.mp hP.1)).resolve_left nr
    exact
      ⟨0, v, by
        rw [show Point.zero = (0 : (localCurve a b).Point) from rfl, zero_add]
        simpa [ht] using hQ⟩
  | some x y hh =>
    cases Q with
    |
      zero =>
      have hs : s = 0 := (mul_eq_zero.mp (PadicInt.coe_eq_zero.mp hQ.1)).resolve_left nr
      exact
        ⟨0, w, by
          rw [show Point.zero = (0 : (localCurve a b).Point) from rfl, add_zero]
          simpa [hs] using hP⟩
    | some X Y HH =>
      let A := a * r ^ 4; let B := b * r ^ 6
      let D := 1 - A * t * (w + v) - B * (w ^ 2 + w * v + v ^ 2)
      have ud : IsUnit D := unitRed (by simp [D, A, B, zr])
      let M := (t ^ 2 + t * s + s ^ 2 + A * v ^ 2) * (ud.unit⁻¹).val
      have md : M * D = t ^ 2 + t * s + s ^ 2 + A * v ^ 2 := by
        dsimp only [M]
        rw [mul_assoc,
          show (ud.unit⁻¹).val * D = 1 from
            (congrArg ((ud.unit⁻¹).val * ·) ud.unit_spec.symm).trans ud.unit.inv_val,
          mul_one]
      let c := w - M * t
      have cw : M * t + c = w := by dsimp [c]; ring
      have cv : M * s + c = v := by
        apply mul_right_cancel₀ ud.ne_zero; dsimp only [c]
        change w = t ^ 3 + A * t * w ^ 2 + B * w ^ 3 at e1
        change v = s ^ 3 + A * s * v ^ 2 + B * v ^ 3 at e2
        dsimp only [D] at md ⊢; linear_combination (s - t) * md + e1 - e2
      let H := 1 + A * M ^ 2 + B * M ^ 3
      have uh : IsUnit H := unitRed (by simp [H, A, B, zr])
      let j := c * (2 * a * M + 3 * b * r ^ 2 * M ^ 2) * (uh.unit⁻¹).val
      have jh : j * H = c * (2 * a * M + 3 * b * r ^ 2 * M ^ 2) := by
        dsimp only [j]
        rw [mul_assoc,
          show (uh.unit⁻¹).val * H = 1 from
            (congrArg ((uh.unit⁻¹).val * ·) uh.unit_spec.symm).trans uh.unit.inv_val,
          mul_one]
      let u := t + s + r ^ 4 * j
      refine ⟨j, M * u - c, ?_⟩
      have mrel :
        (r ^ 2 * M) *
            (1 - a * (r * t) * (r ^ 3 * w + r ^ 3 * v) -
              b * ((r ^ 3 * w) ^ 2 + (r ^ 3 * w) * (r ^ 3 * v) + (r ^ 3 * v) ^ 2)) =
          (r * t) ^ 2 + (r * t) * (r * s) + (r * s) ^ 2 + a * (r ^ 3 * v) ^ 2 :=
        by dsimp only [D, A, B] at md; linear_combination r ^ 2 * md
      have m1 : (r ^ 2 * M) * (r * t) + r ^ 3 * c = r ^ 3 * w := by
        linear_combination r ^ 3 * cw
      have m2 : (r ^ 2 * M) * (r * s) + r ^ 3 * c = r ^ 3 * v := by
        linear_combination r ^ 3 * cv
      have hd : (1 + a * (r ^ 2 * M) ^ 2 + b * (r ^ 2 * M) ^ 3) = H := by
        dsimp [H, A, B]
        ring
      have hne :
        (1 + (a : ℚ_[p]) * ((r ^ 2 * M : ℤ_[p]) : ℚ_[p]) ^ 2 +
            (b : ℚ_[p]) * ((r ^ 2 * M : ℤ_[p]) : ℚ_[p]) ^ 3) ≠
          0 :=
        by exact_mod_cast PadicInt.coe_ne_zero.mpr (hd.symm ▸ uh.ne_zero)
      have he :=
        chord (a : ℚ_[p]) (b : ℚ_[p]) x y X Y (r * t : ℤ_[p]) (r ^ 3 * w : ℤ_[p])
          (r * s : ℤ_[p]) (r ^ 3 * v : ℤ_[p]) (r ^ 2 * M : ℤ_[p]) (r ^ 3 * c : ℤ_[p]) hh
          HH hP.1 hP.2 hQ.1 hQ.2
          (by
            simpa only [PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_add,
              PadicInt.coe_one, PadicInt.coe_sub] using
              congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) mrel)
          (by
            simpa only [PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_add,
              PadicInt.coe_one, PadicInt.coe_sub] using
              congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) m1)
          (by
            simpa only [PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_add,
              PadicInt.coe_one, PadicInt.coe_sub] using
              congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) m2)
          hne
      have next :
        ((r * u : ℤ_[p]) : ℚ_[p]) =
          (r * t : ℤ_[p]) + (r * s : ℤ_[p]) +
            ((r ^ 3 * c : ℤ_[p]) : ℚ_[p]) *
                (2 * (a : ℚ_[p]) * (r ^ 2 * M : ℤ_[p]) +
                  3 * (b : ℚ_[p]) * ((r ^ 2 * M : ℤ_[p]) : ℚ_[p]) ^ 2) /
              (1 + (a : ℚ_[p]) * ((r ^ 2 * M : ℤ_[p]) : ℚ_[p]) ^ 2 +
                (b : ℚ_[p]) * ((r ^ 2 * M : ℤ_[p]) : ℚ_[p]) ^ 3) := by
        rw [← sub_eq_iff_eq_add', eq_div_iff hne]
        have eq :
          (r * u - (r * t + r * s)) * (1 + a * (r ^ 2 * M) ^ 2 + b * (r ^ 2 * M) ^ 3) =
            r ^ 3 * c * (2 * a * (r ^ 2 * M) + 3 * b * (r ^ 2 * M) ^ 2) :=
          by rw [hd]; dsimp only [u]; linear_combination r ^ 5 * jh
        have lifted := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) eq
        push_cast at lifted ⊢; exact lifted
      change coord _ _ _ at he; rw [← next] at he
      have last :
        ((r ^ 2 * M : ℤ_[p]) : ℚ_[p]) * ((r * u : ℤ_[p]) : ℚ_[p]) -
            ((r ^ 3 * c : ℤ_[p]) : ℚ_[p]) =
          ((r ^ 3 * (M * u - c) : ℤ_[p]) : ℚ_[p]) :=
        by push_cast; ring
      rw [last] at he; exact he

private noncomputable abbrev rad (p n : ℕ) [Fact p.Prime] : ℤ_[p] := (p:ℤ_[p])^n
omit [DecidableEq ℚ_[p]] in
private lemma radNe (n : ℕ) : rad p n ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
omit [DecidableEq ℚ_[p]] in
private lemma radZero {n : ℕ} (hn : 0 < n) : PadicInt.toZMod (rad p n) = 0 := by
  rw [rad, map_pow, map_natCast, ZMod.natCast_self, zero_pow hn.ne']
omit [DecidableEq ℚ_[p]] in
private lemma radAdd (n m : ℕ) : rad p (n + m) = rad p n * rad p m :=
  pow_add ..
private noncomputable def layer (a b : ℤ_[p]) (n : ℕ) (hn : 0 < n) :
    AddSubgroup (localCurve a b).Point where
  carrier := {P | ∃ t w : ℤ_[p], ic P (rad p n*t) ((rad p n)^3*w)}
  zero_mem' := ⟨0,0,by change ((rad p n*0:ℤ_[p]):ℚ_[p])=0 ∧ (((rad p n)^3*0:ℤ_[p]):ℚ_[p])=0; simp⟩
  add_mem' := by
    rintro P Q ⟨t,w,hw⟩ ⟨s,v,hv⟩
    obtain ⟨j,z,he⟩ := localAdd (radNe n) (radZero hn) hw hv
    exact ⟨_,z,he⟩
  neg_mem' := by
    rintro P ⟨t,w,h⟩
    exact ⟨-t,-w,by simpa only [ic,mul_neg,PadicInt.coe_neg] using negCoord h⟩
private noncomputable def param {a b : ℤ_[p]} {n : ℕ} {hn : 0 < n} (P : layer a b n hn) :
    ℤ_[p] := P.prop.choose
private lemma paramSpec {a b : ℤ_[p]} {n : ℕ} {hn : 0 < n} (P : layer a b n hn) :
    ∃ w : ℤ_[p], ic P.val (rad p n * param P) ((rad p n) ^ 3 * w) :=
  P.prop.choose_spec
private lemma paramEq {a b t w : ℤ_[p]} {n : ℕ} {hn : 0 < n} (P : layer a b n hn)
    (h : ic P.val (rad p n * t) ((rad p n) ^ 3 * w)) : param P = t := by
  obtain ⟨_, he⟩ := paramSpec P
  exact mul_left_cancel₀ (radNe n) (Subtype.ext ((uniqueCoord he h).1))
private lemma deeper {a b : ℤ_[p]} {n : ℕ} {hn : 0 < n} (P : layer a b n hn) (j : ℕ) :
    P.val ∈ layer a b (n + j) (by omega) ↔ rad p j ∣ param P := by
  obtain ⟨w, hw⟩ := paramSpec P
  constructor
  · rintro ⟨t, v, h⟩; rw [radAdd, mul_assoc, mul_pow, mul_assoc] at h
    exact ⟨t, paramEq P h⟩
  · rintro ⟨t, he⟩; obtain ⟨d, ed⟩ := wFactor (radZero hn) (scaledRel (radNe n) hw)
    refine ⟨t, t ^ 3 * d, ?_⟩
    rw [he, ed, he] at hw; rw [radAdd, mul_assoc, mul_pow, mul_assoc]; convert hw using 2
    ring
private noncomputable def reduction {a b : ℤ_[p]} {n : ℕ} {hn : 0 < n} :
    layer a b n hn →+ ZMod (p^(4*n)) where
  toFun P := PadicInt.toZModPow (4*n) (param P)
  map_zero' := by
    have e : param (0:layer a b n hn)=0 := paramEq (w:=0) _ (by change _=0 ∧ _=0; simp)
    rw [e,map_zero]
  map_add' P Q := by
    obtain ⟨w,hw⟩ := paramSpec P; obtain ⟨v,hv⟩ := paramSpec Q
    obtain ⟨j,z,h⟩ := localAdd (radNe n) (radZero hn) hw hv
    have eq := paramEq (P+Q) h
    have z0 : PadicInt.toZModPow (4*n) ((rad p n)^4)=0 := by
      change (rad p n) ^ 4 ∈ RingHom.ker _
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, rad, ← pow_mul, Nat.mul_comm n 4]
    rw [eq,map_add,map_add,map_mul,z0,zero_mul,add_zero]
private lemma redKer {a b : ℤ_[p]} {n : ℕ} {hn : 0 < n} :
    (reduction (a := a) (b := b) (hn := hn)).ker =
      (layer a b (5 * n) (by omega)).addSubgroupOf (layer a b n hn) := by
  ext P
  change PadicInt.toZModPow (4 * n) (param P) = 0 ↔ P.val ∈ layer a b (5 * n) (by omega)
  change param P ∈ RingHom.ker _ ↔ _
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simpa only [show n + 4 * n = 5 * n by omega] using (deeper P (4 * n)).symm
private lemma pDepth {a b : ℤ_[p]} {n : ℕ} {hn : 0 < n} (P : layer a b n hn)
    (h : P.val ∉ layer a b (n + 1) (by omega)) :
    p • P.val ∈ layer a b (n + 1) (by omega) ∧ p • P.val ∉ layer a b (n + 2) (by omega) := by
  change (p • P : layer a b n hn).val ∈ _ ∧ (p • P : layer a b n hn).val ∉ _
  rw [deeper, deeper]; rw [deeper] at h
  have eq := map_nsmul (reduction (a := a) (b := b) (hn := hn)) p P
  change
    PadicInt.toZModPow (4 * n) (param (p • P)) =
      p • PadicInt.toZModPow (4 * n) (param P) at eq
  have dv : rad p (4 * n) ∣ param (p • P) - (p : ℤ_[p]) * param P := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
    change PadicInt.toZModPow _ _ = 0
    rw [map_sub, map_mul, map_natCast, eq, nsmul_eq_mul, sub_self]
  have le : rad p 2 ∣ rad p (4 * n) := pow_dvd_pow _ (by omega)
  obtain ⟨k, hk⟩ := le.trans dv
  have diff : param (p • P) = (p : ℤ_[p]) * (param P + p * k) := by
    change _ = (_ ^ 2) * k at hk; linear_combination hk
  change (p : ℤ_[p]) ^ 1 ∣ _ ∧ ¬(p : ℤ_[p]) ^ 2 ∣ _
  rw [pow_one, diff, pow_two, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  refine ⟨dvd_mul_right .., fun d => h ?_⟩
  simpa [rad] using (dvd_add_left (dvd_mul_right (p : ℤ_[p]) k)).mp d

open PowerSeries Filter
open scoped Topology PowerSeries.WithPiTopology
private lemma linearTopology (p : ℕ) [Fact p.Prime] : IsLinearTopology ℤ_[p] ℤ_[p] := by
  let ball (r : { t : ℝ // 0 < t }) : Ideal ℤ_[p] :=
    { carrier := {x | ‖x‖ < r.val}
      zero_mem' := by simpa using r.prop
      add_mem' := fun {x y} hx hy => (PadicInt.nonarchimedean x y).trans_lt (max_lt hx hy)
      smul_mem' := fun a x hx => by
        change ‖a * x‖ < r.val; rw [norm_mul]
        exact
          ((mul_le_mul_of_nonneg_right (PadicInt.norm_le_one a) (norm_nonneg x)).trans_eq
                (one_mul _)).trans_lt
            hx }
  apply
    IsLinearTopology.mk_of_hasBasis ℤ_[p] (S := Ideal ℤ_[p]) (s := ball) (p := fun _ =>
      True)
  apply Metric.nhds_basis_ball.to_hasBasis
  · intro r hr; exact ⟨⟨r, hr⟩, trivial, by simp [ball, Metric.ball, dist_zero_right]⟩
  · intro r _; exact ⟨r.val, r.prop, by simp [ball, Metric.ball, dist_zero_right]⟩

local instance fiveStepSeriesLinearTopology {p : ℕ} [Fact p.Prime] : IsLinearTopology ℤ_[p] ℤ_[p] :=
  linearTopology p


private lemma liftParameter (a b : ℤ_[p]) (d : (localCurve a b).Δ ≠ 0) {n : ℕ}
    (hn : 0 < n) (t : ℤ_[p]) : ∃ P : layer a b n hn, param P = t := by
  let r := rad p n; let z := r * t
  have hr : r ≠ 0 := radNe n
  have zz : PadicInt.toZMod z = 0 := by simp [z, r, radZero hn]
  have hnorm : ‖z‖ < 1 :=
    PadicInt.not_isUnit_iff.mp (fun h => (h.map PadicInt.toZMod).ne_zero zz)
  let ev :=
    PowerSeries.eval₂Hom (φ := RingHom.id ℤ_[p]) continuous_id (a := z)
      (show HasEval z from tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm)
  have ex : ev X = z := by dsimp only [ev]; rw [coe_eval₂Hom, eval₂_X]
  have ec (c : ℤ_[p]) : ev (C c) = c := by
    dsimp only [ev]; rw [coe_eval₂Hom, eval₂_C]
    rfl
  let W := sw a b; let w := ev W.formalW
  obtain ⟨f, hf, he⟩ := W.exists_eq_X_pow_three_mul
  have eq : w = z ^ 3 * ev f := by change ev W.formalW = _; rw [he, map_mul, map_pow, ex]
  let v := t ^ 3 * ev f
  have wv : w = r ^ 3 * v := by rw [eq]; simp [z, v, mul_pow, mul_assoc]
  by_cases zero : t = 0
  · subst t; refine ⟨0, paramEq (w := 0) _ ?_⟩; change _ = 0 ∧ _ = 0; simp
  have nw : w ≠ 0 :=
    eq ▸
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero hr zero))
        (((PowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)).map ev).ne_zero)
  have rel : w = z ^ 3 + a * z * w ^ 2 + b * w ^ 3 := by
    have e := congrArg ev W.formalW_eq
    simpa only [map_add, map_mul, map_pow, ex, ec, W, sw, zero_mul, add_zero] using e
  let x := (z : ℚ_[p]) / (w : ℚ_[p]); let y := (1 : ℚ_[p]) / (w : ℚ_[p])
  have wK := PadicInt.coe_ne_zero.mpr nw
  have heq : (localCurve a b).Equation x y := by
    rw [equation_iff]
    change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + (a : ℚ_[p]) * x + b
    simp only [zero_mul, add_zero]; dsimp only [x, y]; field_simp [wK]
    have e := congrArg (fun i : ℤ_[p] => (i : ℚ_[p])) rel; push_cast at e
    linear_combination e
  let P :=
    Point.some x y (((localCurve a b).equation_iff_nonsingular_of_Δ_ne_zero d).mp heq)
  have cp : ic P (r * t) (r ^ 3 * v) := by
    change (z : ℚ_[p]) * y = x ∧ ((r ^ 3 * v : ℤ_[p]) : ℚ_[p]) * y = 1; rw [← wv]
    dsimp only [x, y]; constructor <;> field_simp [wK]
  exact ⟨⟨P, t, v, cp⟩, paramEq _ cp⟩
private lemma ontoRed (a b : ℤ_[p]) (d : (localCurve a b).Δ ≠ 0) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (reduction (a := a) (b := b) (hn := hn)) := by
  intro x
  obtain ⟨t, ht⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) (4 * n)) x
  obtain ⟨P, hP⟩ := liftParameter a b d hn t
  exact ⟨P, by change PadicInt.toZModPow _ (param P) = _; rw [hP, ht]⟩
private noncomputable abbrev idealLayer (p n : ℕ) [Fact p.Prime] :=
  (Ideal.span {rad p n}).toAddSubgroup
private noncomputable def scaleIso (p n : ℕ) [Fact p.Prime] : ℤ_[p] ≃+ idealLayer p n := by
  let f : ℤ_[p] →+ idealLayer p n := {
    toFun := fun t => ⟨rad p n*t,Ideal.mem_span_singleton.mpr ⟨t,rfl⟩⟩
    map_add' := fun _ _ => Subtype.ext (mul_add ..)
    map_zero' := Subtype.ext (mul_zero _) }
  refine AddEquiv.ofBijective f ⟨fun x y e => mul_left_cancel₀ (radNe n)
    (congrArg Subtype.val e), ?_⟩
  intro x; obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp x.prop
  exact ⟨z, Subtype.ext hz.symm⟩
private lemma standardIso (p n : ℕ) [Fact p.Prime] :
    Nonempty
      ((idealLayer p n ⧸ (idealLayer p (5 * n)).addSubgroupOf (idealLayer p n)) ≃+
        ZMod (p ^ (4 * n))) := by
  let E := scaleIso p n
  let f := (PadicInt.toZModPow (p := p) (4 * n)).toAddMonoidHom.comp E.symm.toAddMonoidHom
  have ker : f.ker = (idealLayer p (5 * n)).addSubgroupOf (idealLayer p n) := by
    ext x; obtain ⟨t, rfl⟩ := E.surjective x
    change
      PadicInt.toZModPow _ (E.symm (E t)) = 0 ↔ (rad p n * t) ∈ Ideal.span {rad p (5 * n)}
    rw [E.symm_apply_apply, Ideal.mem_span_singleton, show 5 * n = n + 4 * n by omega,
      radAdd, mul_dvd_mul_iff_left (radNe _)]
    change t ∈ RingHom.ker _ ↔ _; rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [← ker]
  exact
    ⟨QuotientAddGroup.quotientKerEquivOfSurjective f
        (fun z => by
          obtain ⟨u, e⟩ :=
            ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) (4 * n)) z
          exact
            ⟨E u, by
              change PadicInt.toZModPow _ (E.symm (E u)) = z
              rw [E.symm_apply_apply, e]⟩)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The parameter X/Y identifies the p-adic elliptic point quotient at depths n and 5n.**
Let $E:y^2=x^3+ax+b$ with $a,b\in\mathbb Z_p$, and for $n\ge1$ let $E^n$ be the identity together
with the points of $E(\mathbb Q_p)$ with $p^{-n}x/y\in\mathbb Z_p$ and $p^{-3n}/y\in\mathbb Z_p$.
Then $x/y$ identifies $E^n/E^{5n}$ with the additive quotient of pⁿℤₚ by p⁵ⁿℤₚ, of order p⁴ⁿ.
Multiplying a point of exact depth n by p increases its depth by exactly one.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), Chapter II, Theorem 4.1(c), pp. 62–64, and Lemma 5.9 and its application, pp. 67–68. The quotient, cardinality and exact-depth statement are derived here; the formal group of $E$ is taken as known. -/
public theorem short_weierstrass_five_step_formal_parameter_quotient
    (p : ℕ) [hp : Fact p.Prime] [DecidableEq ℚ_[p]] (a b : ℤ_[p]) :
    let E : Affine ℚ_[p] := ⟨0, 0, 0, a, b⟩
    let I (k : ℕ) := (Ideal.span {(p:ℤ_[p])^k}).toAddSubgroup
    E.Δ≠0 → ∃ F : (n : ℕ) → 0 < n → AddSubgroup E.Point,
      (∀ n hn (P : E.Point), P∈F n hn ↔ ∃ t w : ℤ_[p],
        match P with
        | .zero => (p:ℚ_[p])^n*t=0 ∧ (p:ℚ_[p])^(3*n)*w=0
        | .some x y _ => (p:ℚ_[p])^n*t*y=x ∧ (p:ℚ_[p])^(3*n)*w*y=1) ∧
      ∀ n (hn : 0 < n), let G := F n hn; let H := (F (5*n) (by omega)).addSubgroupOf G
        (∃ f : G →+ ZMod (p^(4*n)), Function.Surjective f ∧ f.ker=H ∧
          ∀ (P : G) x y (h : E.Nonsingular x y) (t : ℤ_[p]), P.val=Point.some x y h →
            (p:ℚ_[p])^n*t*y=x → f P=PadicInt.toZModPow (4*n) t) ∧
        Nonempty ((G ⧸ H) ≃+ (I n ⧸ (I (5*n)).addSubgroupOf (I n))) ∧
        Nat.card (G ⧸ H)=p^(4*n) ∧
        ∀ P∈G, P∉F (n+1) (by omega) → p • P∈F (n+1) (by omega) ∧ p • P∉F (n+2) (by omega) := by
  intro E I d
  refine ⟨layer a b,?_,?_⟩
  · intro n hn P; change (∃ t w : ℤ_[p],ic P (rad p n*t) ((rad p n)^3*w)) ↔ _
    apply exists_congr; intro t; apply exists_congr; intro w
    cases P <;> simp only [ic, coord, rad, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast, ← pow_mul, Nat.mul_comm n 3]
  · intro n hn G H
    let f := reduction (a:=a) (b:=b) (hn:=hn)
    have onto := ontoRed a b d hn
    have fk : f.ker=H := redKer
    have iso : Nonempty ((G ⧸ H) ≃+ ZMod (p^(4*n))) := by
      rw [← fk]; exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f onto⟩
    let e := iso.some
    refine ⟨⟨f, onto, fk, ?_⟩, ⟨e.trans (standardIso p n).some.symm⟩,
      (Nat.card_congr e.toEquiv).trans (Nat.card_zmod _), ?_⟩
    · intro P x y h t ep et
      obtain ⟨w,hw⟩ := paramSpec P
      rw [ep] at hw; have wy := hw.2
      have ny : y ≠ 0 := right_ne_zero_of_mul (wy.trans_ne one_ne_zero)
      have e : param P=t := by
        apply Subtype.ext
        apply mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero :
          (p : ℚ_[p]) ≠ 0))
        apply mul_right_cancel₀ ny
        have he : (p : ℚ_[p]) ^ n * (param P : ℚ_[p]) * y = x := by
          simpa only [rad, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] using hw.1
        exact he.trans et.symm
      change PadicInt.toZModPow _ (param P)=_; rw [e]
    · intro P h hn1; exact pDepth (⟨P,h⟩ : layer a b n hn) hn1
end WeierstrassCurve.Affine
