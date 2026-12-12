/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.Isogeny
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul

namespace MetaMathlibExt
namespace SixTorsion
open WeierstrassCurve Affine
public instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- The quadratic field obtained by adjoining a square root of minus one. -/
public abbrev L := QuadraticAlgebra (ZMod 7) (-1) 0
public instance noRoot : Fact (∀ r : ZMod 7, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide⟩
private instance finiteL : Fintype L := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 :
    ZMod 7) 0).symm
/-- The square root of minus one with coordinates zero and one. -/
@[expose] public def I : L := ⟨0, 1⟩
/-- The quartic twist parameter three plus twice the square root of minus one. -/
@[expose] public def U : L := 3 + 2 * I
/-- The short Weierstrass model with linear coefficient one plus the chosen square root. -/
@[expose] public def curve {K : Type*} [Field K] (a : K) : WeierstrassCurve K := ⟨0, 0, 0, a, 0⟩
variable {K : Type*} [Field K]
/-- Coordinates of a point, with a separate value for infinity. -/
@[expose] public def coords {a : K} : (curve a).toAffine.Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)
private lemma cinj (a : K) : Function.Injective (coords (a := a)) := by
  intro P Q; cases P <;> cases Q <;> simp [coords, Point.some.injEq]
private def add [DecidableEq K] (a : K) : Option (K × K) → Option (K × K) → Option (K × K)
  | none, B => B
  | A, none => A
  | some (x, y), some (z, w) => if x = z ∧ y = -w then none else
      let m := if x = z then (3 * x ^ 2 + a) / (2 * y) else (w - y) / (z - x)
      let k := m ^ 2 - x - z; some (k, m * (x - k) - y)
private lemma cadd [DecidableEq K] (a : K) (P Q : (curve a).toAffine.Point) :
    coords (P + Q) = add a (coords P) (coords Q) := by
  cases P with
  | zero => change coords (0 + Q) = _; rw [zero_add]; rfl
  | some x y h => cases Q with
    | zero => change coords ((Point.some x y h) + 0) = _; rw [add_zero]; rfl
    | some z w h' =>
      have ny : (curve a).toAffine.negY z w = -w := by simp [Affine.negY, curve]
      by_cases e : x = z ∧ y = -w
      · rw [Point.add_of_Y_eq e.1 (ny ▸ e.2)]; simp [coords, add, e]
      · rw [Point.add_some (by simpa only [ny] using e)]
        simp only [coords, add, ite_eq_right e]
        congr 1; apply Prod.ext
        all_goals simp [Affine.slope, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, curve]
        all_goals split_ifs <;> grind
private def mult [DecidableEq K] (a : K) (p : Option (K × K)) : ℕ → Option (K × K)
  | 0 => none
  | n + 1 => add a (mult a p n) p
private lemma cmul [DecidableEq K] (a : K) (P : (curve a).toAffine.Point) (n : ℕ) :
    coords (n • P) = mult a (coords P) n := by
  induction n with
  | zero => simp [coords, mult]
  | succ n ih => rw [succ_nsmul, cadd, ih]; rfl
private def tr (g : K →+* K) (u : K) := Option.map fun p : K × K => (u ^ 2 * g p.1, u ^ 3 * g p.2)
private lemma trLaw [DecidableEq K] (a u : K) (g : K →+* K) (hu : u ≠ 0) (ha : u ^ 4 * g a = a)
    (p q : Option (K × K)) : tr g u (add a p q) = add a (tr g u p) (tr g u q) := by
  cases p with
  | none => rfl
  | some p => cases q with
    | none => cases p; rfl
    | some q =>
      rcases p with ⟨x, y⟩; rcases q with ⟨z, w⟩
      have ex : u ^ 2 * g x = u ^ 2 * g z ↔ x = z := (mul_right_inj' (pow_ne_zero _
          hu)).trans g.injective.eq_iff
      have ey : u ^ 3 * g y = -(u ^ 3 * g w) ↔ y = -w := by
        rw [←mul_neg, ←map_neg]
        exact (mul_right_inj' (pow_ne_zero _ hu)).trans g.injective.eq_iff
      by_cases e : x = z ∧ y = -w
      · simp [tr, add, e]
      · simp only [tr, Option.map_some, add, ex, ey, ite_eq_right e]
        by_cases hx : x = z
        · have sl : (3 * (u ^ 2 * g x) ^ 2 + a) / (2 * (u ^ 3 * g y)) = u * g ((3 * x ^ 2 +
            a) / (2 * y)) := by
            simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat]
            nth_rw 1 [←ha]
            by_cases h : 2 * g y = 0
            · have : 2 * (u ^ 3 * g y) = 0 := by linear_combination u ^ 3 * h
              rw [this, h]; simp
            · have n : 2 * (u ^ 3 * g y) ≠ 0 := by
                convert mul_ne_zero (pow_ne_zero 3 hu) h using 1; ring
              field_simp [n, h]
          simp only [ite_eq_left hx, sl, map_sub, map_pow, map_mul]; congr 2 <;> ring
        · have sl : (u ^ 3 * g w - u ^ 3 * g y) / (u ^ 2 * g z - u ^ 2 * g x) = u * g ((w -
            y) / (z - x)) := by
            rw [map_div₀, map_sub, map_sub, ←mul_sub, ←mul_sub]
            field_simp [hu, sub_ne_zero.mpr (g.injective.ne (Ne.symm hx))]
          simp only [ite_eq_right hx, sl, map_sub, map_pow, map_mul]; congr 2 <;> ring
private def grid (v : Fin 6 × Fin 6) := add (1 + I) (mult (1 + I) (some (I, I)) v.1.val)
  (mult (1 + I) (some (2 + I, 2 * I)) v.2.val)
private lemma gridInj : Function.Injective grid := by
  exact (by decide +kernel : ∀ i j : Fin 6 × Fin 6, grid i = grid j → i = j)
private lemma gridSur (z : Option (L × L)) (h : z.elim true (fun p => decide (p.2 ^ 2 = p.1
    ^ 3 + (1 + I) * p.1)) = true) : ∃ v, grid v = z :=
  (by decide +kernel : ∀ z : Option (L × L), z.elim true (fun p => decide (p.2 ^ 2 = p.1 ^
      3 + (1 + I) * p.1)) = true → ∃ v, grid v = z) z h

private abbrev Cfs := List L
private def put (a : L) (p : Cfs) : Cfs := if a = 0 ∧ p = [] then [] else a::p
private def pAdd : Cfs → Cfs → Cfs
  | [], q => q
  | p, [] => p
  | a::p, b::q => put (a + b) (pAdd p q)
private def pScale (a : L) : Cfs → Cfs
  | [] => []
  | b::p => put (a * b) (pScale a p)
private def pMul : Cfs → Cfs → Cfs
  | [], _ => []
  | a::p, q => pAdd (pScale a q) (put 0 (pMul p q))
private def pPow (p : Cfs) : ℕ → Cfs
  | 0 => [1]
  | n + 1 => pMul (pPow p n) p
private def pSub (p q : Cfs) := pAdd p (pScale (-1) q)
private def eval [Algebra L K] (x : K) : Cfs → K
  | [] => 0
  | a::p => algebraMap L K a + x * eval x p
private lemma putEq [Algebra L K] (x : K) (a : L) (p : Cfs) : eval x (put a p) = algebraMap
    L K a + x * eval x p := by
  unfold put; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp [eval]
  · rfl
private lemma addEq [Algebra L K] (x : K) (p q : Cfs) : eval x (pAdd p q) = eval x p + eval
    x q := by
  induction p generalizing q with
  | nil => simp [pAdd, eval]
  | cons a p ih => cases q <;> simp [pAdd, eval, putEq, ih]; ring
private lemma scaleEq [Algebra L K] (x : K) (a : L) (p : Cfs) : eval x (pScale a p) =
    algebraMap L K a * eval x p := by
  induction p with
  | nil => simp [pScale, eval]
  | cons b p ih => simp [pScale, putEq, eval, ih]; ring
private lemma mulEq [Algebra L K] (x : K) (p q : Cfs) : eval x (pMul p q) = eval x p * eval
    x q := by
  induction p with
  | nil => simp [pMul, eval]
  | cons a p ih => simp [pMul, putEq, scaleEq, addEq, ih, eval]; ring
private lemma powEq [Algebra L K] (x : K) (p : Cfs) (n : ℕ) : eval x (pPow p n) = eval x p ^ n := by
  induction n with
  | zero => simp [pPow, eval]
  | succ n ih => rw [pPow, mulEq, ih, pow_succ]
private lemma subEq [Algebra L K] (x : K) (p q : Cfs) :
    eval x (pSub p q) = eval x p - eval x q := by
  simp [pSub, addEq, scaleEq, sub_eq_add_neg]
private def xx : Cfs := [0, 1]
private abbrev A := 1 + I
private def S₂ : Cfs := [0, 4 * A, 0, 4]
private def S₃ : Cfs := [-A ^ 2, 0, 6 * A, 0, 3]
private def S₄ : Cfs := [-2 * A ^ 3, 0, -10 * A ^ 2, 0, 10 * A, 0, 2]
private def S₅ := pSub (pMul S₄ (pPow S₂ 2)) (pPow S₃ 3)
private def S₆ := pSub (pMul S₃ S₅) (pMul S₃ (pPow S₄ 2))
private def S₇ := pSub (pMul S₅ (pPow S₃ 3)) (pMul (pPow S₄ 3) (pPow S₂ 2))
private def S₈ := pSub (pMul (pMul (pPow S₃ 2) S₄) S₆) (pMul S₄ (pPow S₅ 2))
private def N₇ := pSub (pMul xx (pPow S₇ 2)) (pMul (pMul S₈ S₆) S₂)
private lemma polyCert : N₇ = pMul (pPow xx 49) (pPow S₇ 2) ∧
    S₇ = [S₇.headD 0] ∧ S₇.headD 0 ≠ 0 := by
  decide +kernel
private abbrev wh [Algebra L K] := curve (algebraMap L K A)
open Polynomial in
private lemma evalCert [Algebra L K] (x : K) :
    ((wh (K := K)).Φ 7).eval x = x ^ 49 * ((wh (K := K)).ΨSq 7).eval x ∧ ((wh (K := K)).ΨSq
        7).eval x ≠ 0 := by
  let W := wh (K := K)
  have sq : W.Ψ₂Sq.eval x = eval x S₂ := by
    simp [W, curve, Ψ₂Sq, b₂, b₄, b₆, eval, S₂, map_ofNat]; ring
  have c3 : W.Ψ₃.eval x = eval x S₃ := by
    simp [W, curve, Ψ₃, b₂, b₄, b₆, b₈, eval, S₃, map_ofNat]; ring
  have c4 : W.preΨ₄.eval x = eval x S₄ := by
    simp [W, curve, preΨ₄, b₂, b₄, b₆, b₈, eval, S₄, map_ofNat]; ring
  have r5 := congrArg (Polynomial.eval x) (W.preΨ'_odd 0)
  have r6 := congrArg (Polynomial.eval x) (W.preΨ'_even 0)
  have r7 := congrArg (Polynomial.eval x) (W.preΨ'_odd 1)
  have r8 := congrArg (Polynomial.eval x) (W.preΨ'_even 1)
  norm_num [preΨ'_one, preΨ'_two, preΨ'_three, preΨ'_four, eval_sub, eval_mul, eval_pow,
      c3, c4, sq] at r5 r6 r7 r8
  have a5 : (W.preΨ' 5).eval x = eval x S₅ := by rw [r5]; simp [S₅, subEq, mulEq, powEq]
  have a6 : (W.preΨ' 6).eval x = eval x S₆ := by rw [r6, a5]; simp [S₆, subEq, mulEq, powEq]
  have a7 : (W.preΨ' 7).eval x = eval x S₇ := by rw [r7, a5]; simp [S₇, subEq, mulEq, powEq]
  have a8 : (W.preΨ' 8).eval x = eval x S₈ := by rw [r8, a5, a6]; simp [S₈, subEq, mulEq, powEq]
  have den : (W.ΨSq 7).eval x = (eval x S₇) ^ 2 := by
    rw [show (7 : ℤ) = (7 : ℕ) by rfl, ΨSq_ofNat]; norm_num [a7]
  have num : (W.Φ 7).eval x = eval x N₇ := by
    rw [show (7 : ℤ) = ((6 : ℕ) + 1 : ℤ) by rfl, Φ_ofNat]
    norm_num [a6, a7, a8, sq, N₇, xx, eval, subEq, mulEq, powEq]
  change (W.Φ 7).eval x = _ ∧ (W.ΨSq 7).eval x ≠ 0
  rw [num, den, polyCert.1, mulEq, powEq, powEq]
  simp only [xx, eval, map_zero, map_one, mul_zero, add_zero, mul_one, zero_add]
  refine ⟨trivial, pow_ne_zero _ ?_⟩; have h := congrArg (eval x) polyCert.2.1
  simp only [eval, mul_zero, add_zero] at h
  rw [h]
  exact (_root_.map_ne_zero _).mpr polyCert.2.2

private instance smoothExt [Algebra L K] : (wh (K := K)).IsElliptic := by
  have h : ((curve A).Δ : L) ≠ 0 := by decide +kernel
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hn := (algebraMap L K).injective.ne h
  simpa [wh, curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, map_ofNat] using hn
private lemma nonsing {a : K} [(curve a).IsElliptic] {x y : K} (h : y ^ 2 = x ^ 3 + a * x) :
    (curve a).toAffine.Nonsingular x y := equation_iff_nonsingular.mp (by simpa [curve,
        Affine.equation_iff] using h)
private lemma transEq (a : K) {g : K →+* K} {u : K} (ha : u ^ 4 * g a = a)
    {x y : K} (h : (curve a).toAffine.Nonsingular x y) :
    (u ^ 3 * g y) ^ 2 = (u ^ 2 * g x) ^ 3 + a * (u ^ 2 * g x) := by
  have yy : y ^ 2 = x ^ 3 + a * x := by simpa [curve, Affine.equation_iff] using h.1
  have ey := congrArg g yy; simp only [map_pow, map_add, map_mul] at ey
  rw [←ha]; linear_combination u ^ 6 * ey
private def act {a : K} [(curve a).IsElliptic] (g : K →+* K) (u : K) (ha : u ^ 4 * g a = a) :
    (curve a).toAffine.Point → (curve a).toAffine.Point
  | .zero => 0
  | .some x y h => Point.some (u ^ 2 * g x) (u ^ 3 * g y) (nonsing (transEq a ha h))
private lemma cact {a : K} [(curve a).IsElliptic] (g : K →+* K) (u : K) (ha : u ^ 4 * g a =
    a) (P : (curve a).toAffine.Point) :
    coords (act g u ha P) = tr g u (coords P) := by cases P <;> rfl
private def action [DecidableEq K] {a : K} [(curve a).IsElliptic] (g : K →+* K) (u : K) (hu :
    u ≠ 0) (ha : u ^ 4 * g a = a) : (curve a).toAffine.Point →+ (curve a).toAffine.Point where
  toFun := act g u ha
  map_zero' := rfl
  map_add' P Q := cinj a (by rw [cact, cadd, cadd, cact, cact, trLaw a u g hu ha])
variable [Algebra L K] [CharP K 7] [DecidableEq K]
private abbrev j := algebraMap L K I
private abbrev t := algebraMap L K U
omit [CharP K 7] [DecidableEq K] in
private lemma liftNe (z : L) (h : z ≠ 0) : algebraMap L K z ≠ 0 := (map_ne_zero _).mpr h
omit [CharP K 7] [DecidableEq K] in
private lemma liftEq (r s : L) (h : r = s) : algebraMap L K r = algebraMap L K s := congrArg _ h
private def α : (wh (K := K)).toAffine.Point →+ (wh (K := K)).toAffine.Point :=
  action (frobenius K 7) t (liftNe _ (by decide +kernel)) (by
    change t ^ 4 * (algebraMap L K A) ^ 7 = algebraMap L K A
    simpa only [t, map_mul, map_pow] using (liftEq (K := K) _ _ (by decide +kernel : U ^ 4
        * A ^ 7 = A)))
private def β : (wh (K := K)).toAffine.Point →+ (wh (K := K)).toAffine.Point :=
  action (RingHom.id K) (-j) (neg_ne_zero.mpr (liftNe _ (by decide +kernel))) (by
    simpa only [j, map_mul, map_pow, map_neg, RingHom.id_apply] using
      (liftEq (K := K) _ _ (by decide +kernel : (-I) ^ 4 * A = A)))
private def fr : (wh (K := K)).toAffine.Point →+ (wh (K := K)).toAffine.Point :=
  action ((frobenius K 7).comp (frobenius K 7)) 1 one_ne_zero (by
    change 1 ^ 4 * ((algebraMap L K A) ^ 7) ^ 7 = algebraMap L K A
    simpa only [one_pow, one_mul, map_pow] using (liftEq (K := K) _ _ (by decide +kernel :
        (A ^ 7) ^ 7 = A)))
omit [Algebra L K] [CharP K 7] [DecidableEq K] in
private lemma negc {a : K} (P : (curve a).toAffine.Point) : coords (-P) = (coords P).map
    (fun (x, y) => (x, -y)) := by
  cases P with
  | zero => change coords (-(0:_)) = none; rfl
  | some x y h => rw [Point.neg_some]; simp [coords, curve, Affine.negY]
private lemma ca (P : (wh (K := K)).toAffine.Point) : coords (α P) = (coords P).map
    (fun (x, y) => (t ^ 2 * x ^ 7, t ^ 3 * y ^ 7)) := by cases P <;> rfl
omit [CharP K 7] in
private lemma cb (P : (wh (K := K)).toAffine.Point) : coords (β P) = (coords P).map
    (fun (x, y) => (-x, j * y)) := by
  have e2 : (-j) ^ 2 = (-1 : K) := by
    simpa [j] using liftEq (K := K) _ _ (by decide +kernel : (-I) ^ 2 = -1)
  have e3 : (-j) ^ 3 = (j : K) := by
    simpa [j] using liftEq (K := K) _ _ (by decide +kernel : (-I) ^ 3 = I)
  cases P with
  | zero => rfl
  | some x y h =>
    change some ((-j) ^ 2 * x, (-j) ^ 3 * y) = some (-x, j * y)
    rw [e2, e3, neg_one_mul]
private lemma cf (P : (wh (K := K)).toAffine.Point) : coords (fr P) = (coords P).map
    (fun (x, y) => (x ^ 49, y ^ 49)) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change some (1 ^ 2 * (x ^ 7) ^ 7, 1 ^ 3 * (y ^ 7) ^ 7) = some (x ^ 49, y ^ 49)
    simp [←pow_mul]
private lemma laws (P : (wh (K := K)).toAffine.Point) :
    α (α P) = -fr P ∧ β (β P) = -P ∧ α (β P) = -β (α P) := by
  have e16 : t ^ 2 * ((t : K) ^ 2) ^ 7 = 1 := by
    simpa [t] using liftEq (K := K) _ _ (by decide +kernel : U ^ 2 * (U ^ 2) ^ 7 = 1)
  have e24 : t ^ 3 * ((t : K) ^ 3) ^ 7 = -1 := by
    simpa [t] using liftEq (K := K) _ _ (by decide +kernel : U ^ 3 * (U ^ 3) ^ 7 = -1)
  have ei : (j : K) * j = -1 := by
    simpa [j] using liftEq (K := K) _ _ (by decide +kernel : I * I = -1)
  have e7 : (j : K) ^ 7 = -j := by
    simpa [j] using liftEq (K := K) _ _ (by decide +kernel : I ^ 7 = -I)
  cases P with
  | zero => simp only [show (Point.zero : (wh (K := K)).toAffine.Point) = 0 by rfl,
      map_zero, neg_zero, and_self]
  | some x y h =>
    refine ⟨cinj _ ?_, cinj _ ?_, cinj _ ?_⟩
    · rw [ca, ca, negc, cf]
      change some (t ^ 2 * (t ^ 2 * x ^ 7) ^ 7, t ^ 3 * (t ^ 3 * y ^ 7) ^ 7) = some (x ^
          49, -y ^ 49)
      rw [mul_pow, mul_pow, ←mul_assoc, ←mul_assoc, e16, e24, one_mul, neg_one_mul,
          ←pow_mul, ←pow_mul]
    · rw [cb, cb, negc]
      change some (- -x, j * (j * y)) = some (x, -y)
      rw [neg_neg, ←mul_assoc, ei, neg_one_mul]
    · rw [ca, cb, negc, cb, ca]
      change some (t ^ 2 * (-x) ^ 7, t ^ 3 * (j * y) ^ 7) = some (-(t ^ 2 * x ^ 7), -(j *
          (t ^ 3 * y ^ 7)))
      rw [mul_pow, e7]; congr 1; apply Prod.ext <;> ring
private lemma signLaw {G : Type*} [AddCommGroup G] (f g : G →+ G) (h : ∀ x, f x = g x ∨ f x = -g x)
    {s : G} (h1 : f s = g s) (h2 : g s ≠ -g s) (x : G) : f x = g x := by
  rcases h x with hx|hx
  · exact hx
  rcases h (x + s) with a|a <;> rw [map_add, map_add, h1] at a
  · exact add_right_cancel a
  · exfalso; apply h2; rw [hx, neg_add_rev, add_comm] at a; exact add_right_cancel a
private abbrev emb (z : Option (L × L)) := z.map fun (x, y) => (algebraMap L K x, algebraMap L K y)
omit [CharP K 7] in
private lemma adEmb (p q : Option (L × L)) : emb (K := K) (add A p q) = add (algebraMap L K
    A) (emb p) (emb q) := by
  cases p with
  | none => rfl
  | some p => cases q with
    | none => cases p; rfl
    | some q => rcases p with ⟨x, y⟩; rcases q with ⟨z, w⟩
                have ey : algebraMap L K y = -(algebraMap L K w) ↔ y = -w := by
                  rw [←map_neg]; exact (algebraMap L K).injective.eq_iff
                simp only [emb, Option.map_some, add, (algebraMap L K).injective.eq_iff, ey]
                split_ifs <;> simp [map_div₀, map_ofNat]
omit [CharP K 7] in
private lemma multEmb (p : Option (L × L)) (n : ℕ) : emb (K := K) (mult A p n) = mult
    (algebraMap L K A) (emb p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mult, adEmb, ih]; rfl
private lemma geom (P : (wh (K := K)).toAffine.Point) : fr P = 7 • P := by
  let G := (wh (K := K)).toAffine.Point
  let m : G →+ G := 7 • AddMonoidHom.id G
  have mval (R : G) : m R = 7 • R := rfl
  have sign (R : G) : fr R = m R ∨ fr R = -m R := by
    apply Point.xRep_eq_xRep_iff.mp
    cases R with
    | zero => rfl
    | some x y h =>
      have V := evalCert (K := K) x
      have nz : ((wh (K := K)).ψ 7).evalEval x y ≠ 0 := by
        intro e; apply V.2; rw [←evalEval_ψ_sq _ h.1, e, zero_pow (by decide)]
      obtain ⟨z, hz, eq⟩ := Point.zsmul_some_eq_some_div _ h nz
      rw [mval]
      change _ = Point.xRep ((7 : ℤ) • Point.some x y h)
      rw [eq]
      change ![1 ^ 2 * (x ^ 7) ^ 7, 1] = ![((wh (K := K)).Φ 7).eval x / ((wh (K := K)).ΨSq
          7).eval x, 1]
      rw [V.1, mul_div_cancel_right₀ _ V.2]; simp [←pow_mul]
  let J := (j : K)
  have ec : J ^ 2 = J ^ 3 + algebraMap L K A * J := by
    simpa [J, j, map_pow, map_mul] using liftEq (K := K) _ _ (by decide +kernel : I ^ 2 = I
        ^ 3 + A * I)
  let h := nonsing ec; let S : G := Point.some J J h
  have fS : fr S = S := by
    apply cinj; rw [cf]; change some (J ^ 49, J ^ 49) = some (J, J)
    have a : J ^ 49 = J := by
      simpa [J, j] using liftEq (K := K) _ _ (by decide +kernel : I ^ 49 = I)
    rw [a]
  have mS : m S = S := by
    apply cinj
    rw [mval, cmul]
    change mult _ (emb (some (I, I))) 7 = emb (some (I, I))
    rw [←multEmb]
    congr 1
    decide +kernel
  have neq : m S ≠ -m S := by
    rw [mS]; intro e; have h' := congrArg coords e; rw [negc] at h'
    change some (J, J) = some (J, -J) at h'
    have jn : (j : K) ≠ -j := by
      rw [←map_neg]; exact (algebraMap L K).injective.ne (by decide +kernel)
    exact jn (Prod.mk.inj (Option.some.inj h')).2
  exact signLaw fr m sign (fS.trans mS.symm) neq P

end SixTorsion
open SixTorsion WeierstrassCurve Affine

/-- **Two anticommuting endomorphisms over the field of forty-nine elements.**
Write $i^2=-1$ over the field of seven elements. On $y^2=x^3+(1+i)x$ put $u=3+2i$.
Then $u^4=i$, $u^8=-1$, and the maps $\alpha(x,y)=(u^2x^7,u^3y^7)$ and
$\beta(x,y)=(-x,iy)$ fix infinity. On geometric points the 49-power Frobenius is
multiplication by seven, $\alpha^2=[-7]$, $\beta^2=[-1]$, and $\alpha\beta=-\beta\alpha$.
In the ordered basis $P=(i,i),Q=(2+i,2i)$ of the 36 rational points, the two matrices are
$\alpha=\left(\begin{smallmatrix}1&1\\4&5\end{smallmatrix}\right)$ and
$\beta=\left(\begin{smallmatrix}3&5\\4&3\end{smallmatrix}\right)$ modulo six.
Columns give the coordinates of the images of the basis points.

Source: posed as an exercise in Andrew Sutherland, MIT 18.783 Elliptic Curves, Spring 2021,
Problem Set 6, Problem 1(a)–(e), p. 1,
<https://math.mit.edu/classes/18.783/2021/ProblemSet6.pdf#page=1>. The exercise gives the two basis
points; the matrices in that basis are derived here. -/
public theorem twisted_quaternion_action_on_six_torsion_over_forty_nine :
    Nat.card L = 49 ∧ I ^ 2 = -1 ∧ U ^ 4 = I ∧ U ^ 8 = -1 ∧
    (∀ (K : Type) [Field K] [Algebra L K] [CharP K 7] [DecidableEq K],
      let i := algebraMap L K I
      let u := algebraMap L K U
      let W := curve (algebraMap L K (1 + I))
      ∃ f g : W.toAffine.Point →+ W.toAffine.Point, ∀ R,
        coords (f R) = (coords R).map (fun (x, y) => (u ^ 2 * x ^ 7, u ^ 3 * y ^ 7)) ∧
        coords (g R) = (coords R).map (fun (x, y) => (-x, i * y)) ∧
        coords (7 • R) = (coords R).map (fun (x, y) => (x ^ 49, y ^ 49)) ∧
        f (f R) = -(7 • R) ∧ g (g R) = -R ∧ f (g R) = -g (f R)) ∧
    let W := curve (1 + I)
    ∃ P Q : W.toAffine.Point, ∃ f g : W.toAffine.Point →+ W.toAffine.Point,
      (∀ R, coords (f R) = (coords R).map (fun (x, y) => (U ^ 2 * x ^ 7, U ^ 3 * y ^ 7)) ∧
        coords (g R) = (coords R).map (fun (x, y) => (-x, I * y))) ∧
      coords P = some (I, I) ∧ coords Q = some (2 + I, 2 * I) ∧
      6 • P = 0 ∧ 6 • Q = 0 ∧ Function.Bijective (fun z : Fin 6 × Fin 6 => z.1.val • P +
          z.2.val • Q) ∧
      f P = P + 4 • Q ∧ f Q = P + 5 • Q ∧ g P = 3 • P + 4 • Q ∧ g Q = 5 • P + 3 • Q := by
  have ch : CharP L 7 := charP_of_injective_algebraMap (algebraMap (ZMod 7) L).injective 7
  refine ⟨(Nat.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 7) 0)).trans (by simp),
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro K field alg chK dec
    refine ⟨α, β, fun R => ⟨ca R, cb R, ?_, ?_, (laws R).2⟩⟩
    · exact (congrArg coords (geom R).symm).trans (cf R)
    · exact (laws R).1.trans (congrArg Neg.neg (geom R))
  · let P : (wh (K := L)).toAffine.Point := Point.some I I (nonsing (by decide +kernel))
    let Q : (wh (K := L)).toAffine.Point := Point.some (2 + I) (2 * I) (nonsing (by decide +kernel))
    let f (z : Fin 6 × Fin 6) := z.1.val • P + z.2.val • Q
    have form (z : Fin 6 × Fin 6) : coords (f z) = grid z := by
      dsimp only [f]; rw [cadd, cmul, cmul]; rfl
    have bi : Function.Bijective f := by
      refine ⟨fun i j e => gridInj ((form i).symm.trans ((congrArg coords e).trans (form j))), ?_⟩
      intro R
      have eg : (coords R).elim true (fun p => decide (p.2 ^ 2 = p.1 ^ 3 + (1 + I) * p.1))
          = true := by
        cases R with
        | zero => rfl
        | some x y h =>
          apply decide_eq_true
          simpa [curve, A, Affine.equation_iff] using h.1
      obtain ⟨z, e⟩ := gridSur _ eg; exact ⟨z, cinj _ ((form _).trans e)⟩
    refine ⟨P, Q, α, β, fun R => ⟨ca R, cb R⟩, rfl, rfl, cinj _ ?_, cinj _ ?_, bi, cinj _
        ?_, cinj _ ?_, cinj _ ?_, cinj _ ?_⟩
    · exact (cmul _ P 6).trans (by change mult A (some (I, I)) 6 = none; decide +kernel)
    · exact (cmul _ Q 6).trans (by change mult A (some (2 + I, 2 * I)) 6 = none; decide +kernel)
    · rw [cadd _ P (4 • Q), cmul _ Q 4]; exact (ca P).trans (by decide +kernel)
    · rw [cadd _ P (5 • Q), cmul _ Q 5]; exact (ca Q).trans (by decide +kernel)
    · rw [cadd _ (3 • P) (4 • Q), cmul _ P 3, cmul _ Q 4]
      exact (cb P).trans (by decide +kernel)
    · rw [cadd _ (5 • P) (3 • Q), cmul _ P 5, cmul _ Q 3]
      exact (cb Q).trans (by decide +kernel)
end MetaMathlibExt
