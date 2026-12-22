/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.Isogeny
import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GaussianDual
open WeierstrassCurve Affine
variable {K : Type*} [Field K] [CharZero K]
/-- The domain and codomain, in the order of the two directions. -/
@[expose] public def model (K : Type*) [Field K] (v : Bool) : WeierstrassCurve K :=
  if v then ⟨0, 0, 0, 159, -457⟩ else ⟨0, 0, 0, -21, 47⟩
private instance shortForm (v : Bool) : (model K v).IsShortNF := by
  cases v <;> exact ⟨rfl, rfl, rfl⟩
public instance ellipticModel (v : Bool) : (model K v).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_of_isShortNF, isUnit_iff_ne_zero]
  cases v <;> norm_num [model]
/-- The two rational abscissa functions, before evaluating at a point. -/
@[expose] public def Xmap (v : Bool) (x : K) : K :=
  if v then (x + 372 / (x + 3) - 3844 / (x + 3) ^ 2) / 9 else x - 36 / (x - 1) + 108 / (x - 1) ^ 2
/-- The multiplier on the ordinate in the two directions. -/
@[expose] public def Yscale (v : Bool) (x : K) : K :=
  if v then (1 - 372 / (x + 3) ^ 2 + 7688 / (x + 3) ^ 3) / 27 else 1 + 36 / (x - 1) ^ 2 -
      216 / (x - 1) ^ 3
/-- The affine pole abscissa in each direction. -/
@[expose] public def pole (v : Bool) : K := if v then -3 else 1
private lemma imageEq (v : Bool) {x y : K} (h : (model K v).toAffine.Equation x y)
    (n : x ≠ pole v) : (model K (!v)).toAffine.Equation (Xmap v x) (Yscale v x * y) := by
  cases v <;> simp only [model, Affine.equation_iff, pole, Xmap, Yscale, Bool.not_true,
      Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true, zero_mul, add_zero] at h n ⊢
  · rw [mul_pow, h]; field_simp [sub_ne_zero.mpr n]; ring
  · have t : x + 3 ≠ 0 := by intro e; apply n; linear_combination e
    rw [mul_pow, h]; field_simp [t]; ring
/-- On affine points the rational map uses its coordinate functions; infinity and its poles
map to infinity. -/
public noncomputable def point (v : Bool) : (model K v).toAffine.Point → (model K
    (!v)).toAffine.Point
  | .zero => 0
  | .some x y h => by
    classical
    exact if n : x = pole v then 0 else Affine.Point.mk (imageEq v h.1 n)
private lemma compKernel (v : Bool) {x : K} (n : x ≠ pole v) :
    Xmap v x = pole (!v) ↔ 3 * x ^ 4 + 6 * (model K v).a₄ * x ^ 2 + 12 * (model K v).a₆ * x
        - (model K v).a₄ ^ 2 = 0 := by
  cases v
  · change x ≠ 1 at n; change x - 36 / (x - 1) + 108 / (x - 1) ^ 2 = -3 ↔ _
    have fn := sub_ne_zero.mpr n; field_simp [fn]; dsimp [model]; constructor <;> intro h
    · linear_combination 3 * (x - 1) * h
    · apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : K) ≠ 0) fn))
      linear_combination h
  · change x ≠ -3 at n; have fn : x + 3 ≠ 0 := by intro e; apply n; linear_combination e
    dsimp [Xmap, pole, model]; field_simp [fn]; constructor <;> intro h
    · linear_combination 3 * (x + 3) * h
    · apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : K) ≠ 0) fn))
      linear_combination h
private def f (v : Bool) (x : K) := x ^ 3 + (model K v).a₄ * x + (model K v).a₆
private def slopeNum (v : Bool) (x : K) := 3 * x ^ 2 + (model K v).a₄
private def dx (v : Bool) (x : K) := (slopeNum v x) ^ 2 / (4 * f v x) - 2 * x
private def dy (v : Bool) (x : K) := slopeNum v x * (x - dx v x) / (2 * f v x) - 1
private def m3 (v : Bool) (x : K) := (dy v x - 1) / (dx v x - x)
private lemma dbl [DecidableEq K] {v : Bool} {x y : K} (h : (model K
    v).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h', (2 : ℕ) • Point.some x y h = Point.some (dx v x) (dy v x * y) h' := by
  classical
  let W := (model K v).toAffine
  have he : y ^ 2 = f v x := by cases v <;> simpa [f, Affine.equation_iff, model] using h.1
  have hn : W.negY x y = -y := by cases v <;> simp [W, model, Affine.negY]
  have ne : y ≠ W.negY x y := by rw [hn]; intro e; apply hy; linear_combination e / 2
  rw [two_nsmul, Point.add_self_of_Y_ne ne]
  have sl : W.slope x x y y = slopeNum v x / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl ne, hn]
    cases v <;> dsimp [W, model, slopeNum] <;> field_simp <;> ring
  have ex : W.addX x x (W.slope x x y y) = dx v x := by
    rw [sl]
    dsimp [dx, Affine.addX, W]
    rw [←he]
    cases v <;> dsimp [model] <;> field_simp <;> ring
  have negShort (a b : K) : W.negY a b = -b := by cases v <;> simp [W, model, Affine.negY]
  have ey : W.addY x x y (W.slope x x y y) = dy v x * y := by
    rw [Affine.addY, negShort, Affine.negAddY, ex, sl]; unfold dy; rw [←he]; field_simp; ring
  have H := Affine.nonsingular_add h h (fun a => ne a.2)
  change W.Nonsingular (W.addX x x (W.slope x x y y)) (W.addY x x y (W.slope x x y y)) at H
  rw [ex, ey] at H; exact ⟨H, by simpa only [Point.some.injEq] using And.intro ex ey⟩
private def D (v : Bool) (x : K) := 3 * x ^ 4 + 6 * (model K v).a₄ * x ^ 2 + 12 * (model K
    v).a₆ * x - (model K v).a₄ ^ 2
private def factor (v : Bool) (x : K) := if v then x ^ 3 - 3 * x ^ 2 + 327 * x - 2809 else
    x ^ 3 + x ^ 2 - 41 * x + 147
omit [CharZero K] in
private lemma splitD (v : Bool) (x : K) : D v x = 3 * (x - pole v) * factor v x := by
  cases v <;> dsimp [model, D, pole, factor] <;> ring
private lemma xdiff (v : Bool) (x : K) (h : x ≠ pole v) : Xmap v x - pole (!v) =
    factor v x / ((if v then 9 else 1) * (x - pole v) ^ 2) := by
  cases v
  · change x ≠ 1 at h; dsimp [pole, Xmap, factor]; field_simp [sub_ne_zero.mpr h]; ring
  · change x ≠ -3 at h; have h3 : x + 3 ≠ 0 := by intro t; apply h; linear_combination t
    dsimp [pole, Xmap, factor]; simp only [sub_neg_eq_add]; field_simp [h3]; ring
private lemma dxdiff (v : Bool) (x : K) (hf : f v x ≠ 0) : dx v x - x = -D v x / (4 * f v x) := by
  unfold dx; field_simp [hf]; unfold D f slopeNum; ring
private lemma m3eq (v : Bool) (x : K) (hf : f v x ≠ 0) (hd : D v x ≠ 0) :
    m3 v x = (16 * (f v x) ^ 2 - slopeNum v x * D v x) / (2 * (f v x) * D v x) := by
  unfold m3 dy
  rw [show x - dx v x = D v x / (4 * f v x) by linear_combination -(dxdiff v x hf), dxdiff v x hf]
  field_simp [hf, hd]; ring
private lemma compGood (v : Bool) (x : K) (h0 : x ≠ pole v) (hd : D v x ≠ 0) (hf : f v x ≠ 0) :
    let X := Xmap (!v) (Xmap v x)
    X = (m3 v x) ^ 2 * f v x - dx v x - x ∧
    Yscale (!v) (Xmap v x) * Yscale v x = m3 v x * (x - X) - 1 := by
  have hfct : factor v x ≠ 0 := by intro h; apply hd; rw [splitD, h, mul_zero]
  have dx0 := sub_ne_zero.mpr h0
  have den := xdiff v x h0
  dsimp only; rw [m3eq v x hf hd]
  cases v
  · change x - 1 ≠ 0 at dx0
    dsimp [Xmap, Yscale]
    have den' : (x - 36 / (x - 1) + 108 / (x - 1) ^ 2) + 3 = factor false x / (x - 1) ^ 2 := by
      simpa [Xmap, pole] using den
    rw [den']
    unfold dx
    constructor <;> field_simp [hf, hd, hfct, dx0] <;> dsimp [model, D, factor, f,
        slopeNum] <;> ring
  · change x - (-3) ≠ 0 at dx0; rw [sub_neg_eq_add] at dx0
    have den' : (x + 372 / (x + 3) - 3844 / (x + 3) ^ 2) / 9 - 1 =
        factor true x / (9 * (x + 3) ^ 2) := by
      simpa [Xmap, pole] using den
    dsimp [Xmap, Yscale]
    rw [den']
    unfold dx
    constructor <;> field_simp [hf, hd, hfct, dx0] <;> dsimp [model, D, factor, f,
        slopeNum] <;> ring

omit [CharZero K] in
private lemma tord [DecidableEq K] {v : Bool} {x y : K} (h : (model K v).toAffine.Nonsingular x y)
    (e : D v x = 0) : (3 : ℕ) • Point.some x y h = 0 := by
  change (3 : ℤ) • Point.some x y h = 0; rw [Point.smul_some_eq_zero_iff]
  apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
  rw [evalEval_ψ_sq _ h.1, ΨSq_three, Polynomial.eval_pow]
  have hx : ((model K v).Ψ₃).eval x = D v x := by
    cases v <;> simp [model, D, Ψ₃, b₂, b₄, b₆, b₈] <;> ring
  rw [hx, e, zero_pow (by decide)]
private noncomputable def comp (v : Bool) : (model K v).toAffine.Point → (model K
    v).toAffine.Point :=
  match v with
  | false => point true ∘ point false
  | true => point false ∘ point true
private lemma infinity (v : Bool) : comp (K := K) v 0 = 0 := by cases v <;> rfl
private lemma pr (v : Bool) {x y : K} (h : (model K v).toAffine.Nonsingular x y) :
    point v (Point.some x y h) = 0 ↔ x = pole v := by
  classical
  by_cases e : x = pole v <;> simp [point, e, Point.mk]
private lemma compZero (v : Bool) {x y : K} (h : (model K v).toAffine.Nonsingular x y) (d :
    D v x = 0) :
    comp v (Point.some x y h) = 0 := by
  classical
  by_cases n : x = pole v
  · cases v <;> simp [comp, point, n]
  · have n' := (compKernel v n).mpr d
    cases v <;> simp [comp, point, n, n', Point.mk]
private lemma compAt (v : Bool) {x y : K} (h : (model K v).toAffine.Nonsingular x y) (d : D
    v x ≠ 0) :
    ∃ hh, comp v (Point.some x y h) = Point.some (Xmap (!v) (Xmap v x))
      (Yscale (!v) (Xmap v x) * Yscale v x * y) hh := by
  classical
  have n : x ≠ pole v := fun e => d (by rw [splitD, e, sub_self, mul_zero, zero_mul])
  have n' := (compKernel v n).not.mpr d
  have ns := equation_iff_nonsingular.mp (imageEq (!v) (imageEq v h.1 n) n')
  cases v <;> simp only [Bool.not_false, Bool.not_true] at n' ns ⊢ <;> simpa [comp, point,
      n, n', Point.mk, mul_assoc] using ns
private lemma twoX (v : Bool) (x : K) (h : x ≠ pole v) (hd : D v x ≠ 0) (hf : f v x = 0) :
    Xmap (!v) (Xmap v x) = x := by
  let a := (model K v).a₄; let b := (model K v).a₆
  let t := x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x - 8 *
      b ^ 2 - a ^ 3
  suffices e : Xmap (!v) (Xmap v x) = x - 8 * f v x * t / (D v x) ^ 2 by simpa [hf] using e
  have hfct : factor v x ≠ 0 := by intro e; apply hd; rw [splitD, e, mul_zero]
  have dx0 := sub_ne_zero.mpr h; have den := xdiff v x h
  cases v
  · change x - 1 ≠ 0 at dx0; dsimp [Xmap]
    have den' : (x - 36 / (x - 1) + 108 / (x - 1) ^ 2) + 3 = factor false x / (x - 1) ^ 2 := by
      simpa [Xmap, pole] using den
    rw [den']; field_simp [hd, hfct, dx0]; dsimp [t, a, b, model, D, factor, f]; ring
  · change x - (-3) ≠ 0 at dx0; rw [sub_neg_eq_add] at dx0; dsimp [Xmap]
    have den' : (x + 372 / (x + 3) - 3844 / (x + 3) ^ 2) / 9 - 1 =
        factor true x / (9 * (x + 3) ^ 2) := by
      simpa [Xmap, pole] using den
    rw [den']; field_simp [hd, hfct, dx0]; dsimp [t, a, b, model, D, factor, f]; ring
private lemma composite [DecidableEq K] (v : Bool) (P : (model K v).toAffine.Point) : comp
    v P = 3 • P := by
  cases P with
  | zero => change comp v 0 = 3 • (0:_); rw [infinity, nsmul_zero]
  | some x y h =>
    let W := (model K v).toAffine
    by_cases hd : D v x = 0
    · exact (compZero v h hd).trans (tord h hd).symm
    obtain ⟨hh, H⟩ := compAt v h hd
    have hn : x ≠ pole v := fun e => hd (by rw [splitD, e, sub_self, mul_zero, zero_mul])
    have he : y ^ 2 = f v x := by cases v <;> simpa [f, Affine.equation_iff, model] using h.1
    have negShort (a b : K) : W.negY a b = -b := by cases v <;> simp [W, model, Affine.negY]
    by_cases hy : y = 0
    · subst y; have xx := twoX v x hn hd (by simpa using he.symm)
      have twice : (2 : ℕ) • Point.some x 0 h = 0 := by
        rw [two_nsmul, Point.add_of_Y_eq rfl (by rw [negShort]; simp)]
      rw [H, show 3 = 2 + 1 by decide, succ_nsmul, twice, zero_add]
      simp only [Point.some.injEq]
      exact ⟨xx, mul_zero _⟩
    · have hf : f v x ≠ 0 := he ▸ pow_ne_zero 2 hy
      obtain ⟨hk, hh2⟩ := dbl h hy
      have hx : dx v x ≠ x := sub_ne_zero.mp ((dxdiff v x hf) ▸ div_ne_zero
          (neg_ne_zero.mpr hd) (mul_ne_zero (by norm_num) hf))
      rw [H, show 3 = 2 + 1 by decide, succ_nsmul, hh2, Point.add_of_X_ne hx]
      have sl : W.slope (dx v x) x (dy v x * y) y = m3 v x * y := by
        rw [Affine.slope_of_X_ne hx]; unfold m3; ring
      obtain ⟨X, Y⟩ := compGood v x hn hd hf
      have xx : W.addX (dx v x) x (W.slope (dx v x) x (dy v x * y) y) = Xmap (!v) (Xmap v x) := by
        rw [sl, X]; cases v <;> dsimp [W, Affine.addX, model] <;> rw [mul_pow, he] <;> ring
      simp only [Point.some.injEq]
      refine ⟨xx.symm, ?_⟩
      rw [Affine.addY, negShort, Affine.negAddY, xx, sl, Y]; unfold m3 at *
      field_simp [sub_ne_zero.mpr hx]; ring

omit [CharZero K] in
private lemma vMap {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation K G)
    (cn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (x : K) (hx : 1 < v x) (b : Bool) :
    v (Xmap b x) = v x ∧ x ≠ pole b := by
  have e (z k : K) (nz : v z = 1) (den : v k = v x) : v (z / k) < v x := by
    rw [Valuation.map_div, nz, den]
    exact ((div_lt_one₀ (zero_lt_one.trans hx)).mpr hx).trans hx
  have s (z k : K) (nz : v z = 1) (den : v k = v x) : v (z / k ^ 2) < v x := by
    rw [Valuation.map_div, map_pow, den, nz]
    exact ((div_lt_one₀ (pow_pos (zero_lt_one.trans hx) 2)).mpr (one_lt_pow₀ hx (by
        decide))).trans hx
  have h3 : v (3 : K) = 1 := cn 3 (by decide)
  have h9 : v (9 : K) = 1 := cn 9 (by decide)
  cases b
  · have dv : v (x - 1) = v x := v.map_sub_eq_of_lt_left (by rwa [map_one])
    have a := e 36 (x - 1) (cn 36 (by decide)) dv
    have c := s 108 (x - 1) (cn 108 (by decide)) dv
    have t := v.map_sub_eq_of_lt_left a
    exact ⟨(v.map_add_eq_of_lt_left (by rwa [t])).trans t, fun h => (ne_of_gt hx) (by simp
        [h, pole])⟩
  · have dv : v (x + 3) = v x := v.map_add_eq_of_lt_left (by rwa [h3])
    have a := e 372 (x + 3) (cn 372 (by decide)) dv
    have c := s 3844 (x + 3) (cn 3844 (by decide)) dv
    have t := v.map_add_eq_of_lt_left a
    have u := v.map_sub_eq_of_lt_left (show v ((3844 : K) / (x + 3) ^ 2) < v (x + 372 / (x
        + 3)) by rwa [t])
    constructor
    · change v ((x + 372 / (x + 3) - 3844 / (x + 3) ^ 2) / 9) = _
      rw [Valuation.map_div, h9, div_one, u, t]
    · intro h; change x = -3 at h; have k : v x = 1 := by rw [h, Valuation.map_neg, h3]
      exact hx.ne' k
private lemma generic (b : Bool) :
    let W := model ℚ b
    let V := model ℚ (!b)
    ∃ φ : W.Isogeny V, φ.point.xc = Xmap b (genericX W ℚ) ∧
      φ.point.yc = Yscale b (genericX W ℚ) * genericY W ℚ := by
  let W := model ℚ b; let V := model ℚ (!b); let L := W.toAffine.FunctionField
  let charL : CharZero L := CharZero.of_addMonoidHom (algebraMap ℚ L).toAddMonoidHom
      (map_one (algebraMap ℚ L)) (algebraMap ℚ L).injective
  let x := genericX W ℚ; let y := genericY W ℚ; let v := W.valuationAtInfinity
  have h : 1 < v x := by
    change (1 : WithZero (Multiplicative ℤ)) < W.valuationAtInfinity (genericX W ℚ)
    rw [show W.valuationAtInfinity (genericX W ℚ) = WithZero.exp 2 from
        W.valuationAtInfinity_affineX, ←WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have cn (n : ℕ) (nn : n ≠ 0) : v (n : L) = 1 := by
    have e := W.valuationAtInfinity_algebraMap_constant (show (n : ℚ) ≠ 0 by exact_mod_cast nn)
    change W.valuationAtInfinity (n : W.toAffine.FunctionField) = 1
    simpa only [map_natCast] using e
  have vv := vMap v cn x h b
  have bc (i : Bool) (alg : Algebra ℚ L) : @Affine.baseChange ℚ _ (model ℚ i) L _ alg =
      (model L i).toAffine := by
    cases i <;> ext <;> simp [Affine.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, model, map_ofNat]
  have liftEq {i : Bool} {alg : Algebra ℚ L} {a c : L} :
      (@Affine.baseChange ℚ _ (model ℚ i) L _ alg).Equation a c ↔
        (model L i).toAffine.Equation a c := by
        rw [bc]
  have eq : (model L b).toAffine.Equation x y := liftEq.mp (generic_equation W ℚ)
  have im := imageEq b eq vv.2
  refine ⟨⟨Point.mk (liftEq.mpr im), ?_⟩, rfl, rfl⟩
  · exact Or.inr (show 1 < v (Xmap b x) from vv.1 ▸ h)
private lemma kerAt (b : Bool) {x y : K} (h : (model K b).toAffine.Nonsingular x y) :
    point b (Point.some x y h) = 0 ↔ x = pole b ∧ y ^ 2 = if b then -961 else 27 := by
  rw [pr]; refine ⟨fun e => ⟨e, ?_⟩, And.left⟩; subst x
  have z := h.1; cases b <;> norm_num [Affine.equation_iff, pole, model] at z ⊢ <;> exact z
private lemma rationalKernel (b : Bool) {P : (model ℚ b).toAffine.Point} : point b P = 0 ↔
    P = 0 := by
  cases P with
  | zero => exact iff_of_true rfl rfl
  | some x y h =>
    rw [kerAt]; refine iff_of_false ?_ (Point.some_ne_zero _)
    rintro ⟨_, e⟩; cases b
    · change y ^ 2 = 27 at e
      have no : ¬IsSquare (3 : ℚ) := by norm_num
      apply no; exact ⟨y / 3, by linear_combination -e / 9⟩
    · change y ^ 2 = -961 at e; nlinarith [sq_nonneg y]

private lemma splitKernel (b : Bool) {r : K} (hr : r ^ 2 = if b then -1 else 3) {x y : K}
    (h : (model K b).toAffine.Nonsingular x y) : point b (Point.some x y h) = 0 ↔
    x = pole b ∧ (y = (if b then 31 else 3) * r ∨ y = -((if b then 31 else 3) * r)) := by
  rw [kerAt]; apply and_congr_right; intro _
  have sq : ((if b then 31 else 3) * r) ^ 2 = (if b then -961 else 27) := by
    rw [mul_pow, hr]; cases b <;> norm_num
  rw [←sq, sq_eq_sq_iff_eq_or_eq_neg]

private lemma geometricKernel (b : Bool) (r : K) (hr : r ^ 2 = if b then -1 else 3) :
    Nat.card {P : (model K b).toAffine.Point // point b P = 0} = 3 := by
  let x : K := pole b
  let z : K := (if b then 31 else 3) * r
  have zz : z ^ 2 = (if b then -961 else 27) := by
    dsimp only [z]; rw [mul_pow, hr]; cases b <;> norm_num
  have eq (y : K) (yy : y ^ 2 = z ^ 2) : (model K b).toAffine.Equation x y := by
    cases b <;> norm_num [model, Affine.equation_iff, x, pole] <;> simpa using yy.trans zz
  have hn : z ≠ -z := by
    intro t; have ze : z = 0 := by linear_combination t / 2
    rw [ze] at zz; cases b <;> norm_num at zz
  let T : (model K b).toAffine.Point := Point.mk (eq z rfl)
  let S : (model K b).toAffine.Point := Point.mk (eq (-z) (by ring))
  have t0 : T ≠ 0 := Point.some_ne_zero _
  have s0 : S ≠ 0 := Point.some_ne_zero _
  have ts : T ≠ S := fun h => hn (congrArg Point.yc h)
  have kt : point b T = 0 := (pr _ _).mpr rfl
  have ks : point b S = 0 := (pr _ _).mpr rfl
  let V := {P : (model K b).toAffine.Point // point b P = 0}
  let g : Fin 3 → V := ![⟨0, rfl⟩, ⟨T, kt⟩, ⟨S, ks⟩]
  have inj : Function.Injective g := by
    intro i j hij; have h := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (t0 h).elim
      | exact (t0 h.symm).elim
      | exact (s0 h).elim
      | exact (s0 h.symm).elim
      | exact (ts h).elim
      | exact (ts h.symm).elim
  have sur : Function.Surjective g := by
    rintro ⟨P, h⟩; cases P with
    | zero => exact ⟨0, rfl⟩
    | some x' y h' =>
      obtain ⟨ex, ey|ey⟩ := (splitKernel b hr h').mp h
      · refine ⟨1, Subtype.ext ?_⟩
        change T = Point.some x' y h'
        exact (Point.some.injEq ..).mpr ⟨ex.symm, ey.symm⟩
      · refine ⟨2, Subtype.ext ?_⟩
        change S = Point.some x' y h'
        exact (Point.some.injEq ..).mpr ⟨ex.symm, ey.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective g ⟨inj, sur⟩).symm).trans (by simp)

private lemma rationalValues : Xmap false (-2 : ℚ) = 22 ∧ Yscale false (-2 : ℚ) * 9 = 117 ∧
    Xmap true (22 : ℚ) = 2134 / 625 ∧ Yscale true (22 : ℚ) * 117 = 60723 / 15625 := by
      norm_num [Xmap, Yscale]
end GaussianDual
open GaussianDual WeierstrassCurve Affine

/-- **A rational three-isogeny and its dual with Gaussian kernel.**
On $y^2=x^3-21x+47$ the normalized isogeny has abscissa
$F(x)=x-36/(x-1)+108/(x-1)^2$ and ordinate $F'(x)y$. Its target is
$y^2=x^3+159x-457$. For $H(x)=x+372/(x+3)-3844/(x+3)^2$ the reverse map has coordinates
$(H(x)/9,H'(x)y/27)$. Both maps send infinity to infinity. The forward kernel has affine
points $(1,\pm3\sqrt3)$, the reverse kernel $(-3,\pm31i)$; neither has a rational affine
point. Their compositions in both orders are tripling on every point, including the poles.
The forward image of $(-2,9)$ is $(22,117)$, and the reverse image of that point is
$(2134/625,60723/15625)$.

Source: posed as an exercise in Andrew Sutherland, MIT 18.783 Elliptic Curves, Spring 2021,
Problem Set 3, Problem 2, p. 1,
<https://math.mit.edu/classes/18.783/2021/ProblemSet3.pdf#page=1>. The dual, its kernel,
the composites and the rational round trip are derived here. -/
public theorem rational_velu_three_isogeny_and_gaussian_dual :
    (∀ b : Bool, ∃ φ : (model ℚ b).Isogeny (model ℚ (!b)),
      φ.point.xc = Xmap b (genericX (model ℚ b) ℚ) ∧
      φ.point.yc = Yscale b (genericX (model ℚ b) ℚ) * genericY (model ℚ b) ℚ) ∧
    (∀ (K : Type) [Field K] [CharZero K] [DecidableEq K],
      (∀ P : (model K false).toAffine.Point, point true (point false P) = 3 • P) ∧
      (∀ Q : (model K true).toAffine.Point, point false (point true Q) = 3 • Q) ∧
      (∀ b : Bool, point (K := K) b 0 = 0) ∧
      ∀ (b : Bool) (r x y : K), r ^ 2 = (if b then -1 else 3) →
        ∀ h : (model K b).toAffine.Nonsingular x y, point b (Point.some x y h) = 0 ↔
          x = (if b then -3 else 1) ∧
          (y = (if b then 31 else 3) * r ∨ y = -((if b then 31 else 3) * r))) ∧
    (∀ (K : Type) [Field K] [CharZero K] (b : Bool) (r : K), r ^ 2 = (if b then -1 else 3) →
      Nat.card {P : (model K b).toAffine.Point // point b P = 0} = 3) ∧
    (∀ (b : Bool) (P : (model ℚ b).toAffine.Point), point b P = 0 ↔ P = 0) ∧
    ∃ h : (model ℚ false).toAffine.Nonsingular (-2) 9,
      let P := Point.some (-2) 9 h
      (point false P).xc = 22 ∧ (point false P).yc = 117 ∧
      (point true (point false P)).xc = 2134 / 625 ∧ (point true (point false P)).yc =
          60723 / 15625 := by
  refine ⟨generic, ?_, fun _ _ _ b r h => geometricKernel b r h, fun b _ => rationalKernel b, ?_⟩
  · intro K inst cz dec
    exact ⟨composite false, composite true, fun b => rfl, fun b r x y hr h => splitKernel b hr h⟩
  · have h : (model ℚ false).toAffine.Nonsingular (-2) 9 := equation_iff_nonsingular.mp (by
      norm_num [model, Affine.equation_iff])
    refine ⟨h, ?_⟩; norm_num [point, Point.mk, Point.xc, Point.yc, pole, Xmap, Yscale]
end MetaMathlibExt
