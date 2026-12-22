/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FifthPairing
open WeierstrassCurve
public instance fifthPairingPrime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
local notation "𝕜" => ZMod 31
/-- The short equation with constant coefficient eleven over the field of thirty-one elements. -/
@[expose] public def curve : WeierstrassCurve (ZMod 31) := ⟨0, 0, 0, 0, 11⟩
private instance smooth31 : curve.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide)⟩
local notation "𝕍" => Option (𝕜 × 𝕜)
/-- Negation in short Weierstrass coordinates. -/
@[expose] public def neg : 𝕍 → 𝕍 := Option.map fun z => (z.1, -z.2)
/-- The chord and tangent law, including infinity. -/
@[expose] public def plus : 𝕍 → 𝕍 → 𝕍
  | none, b => b
  | a, none => a
  | some (x, y), some (z, w) => if x = z ∧ y = -w then none else
    let m := if x = z then 3 * x ^ 2 / (2 * y) else (w - y) / (z - x)
    let u := m ^ 2 - x - z
    some (u, m * (x - u) - y)
private def multiple (a : 𝕍) : ℕ → 𝕍
  | 0 => none
  | n + 1 => plus (multiple a n) a
/-- Affine coordinates with a separate value for infinity. -/
@[expose] public def coords : curve.toAffine.Point → Option (ZMod 31 × ZMod 31)
  | .zero => none
  | .some x y _ => some (x, y)
private lemma inject : Function.Injective coords := by
  intro P Q; cases P <;> cases Q <;> simp [coords, Affine.Point.some.injEq]
private lemma addLaw (P Q : curve.toAffine.Point) : coords (P + Q) = plus (coords P)
    (coords Q) := by
  cases P with
  | zero => change coords (0 + Q) = _; rw [zero_add]; rfl
  | some x y h => cases Q with
    | zero => change coords ((Affine.Point.some x y h) + 0) = _; rw [add_zero]; rfl
    | some z w h' =>
      have ny : curve.toAffine.negY z w = -w := by simp [Affine.negY, curve]
      by_cases e : x = z ∧ y = -w
      · rw [Affine.Point.add_of_Y_eq e.1 (ny ▸ e.2)]; simp [coords, plus, e]
      · rw [Affine.Point.add_some (by simpa only [ny] using e)]; simp only [coords, plus,
          ite_eq_right e]
        congr 1; apply Prod.ext
        all_goals simp [Affine.slope, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, curve]
        all_goals split_ifs <;> grind
private lemma mulLaw (P : curve.toAffine.Point) (n : ℕ) : coords (n • P) = multiple (coords
    P) n := by
  induction n with
  | zero => simp [multiple, coords]
  | succ n ih => rw [succ_nsmul, addLaw, ih]; rfl
private abbrev p : 𝕍 := some (2, 9)
private abbrev q : 𝕍 := some (3, 10)
private def grid (i : Fin 5 × Fin 5) := plus (multiple p i.1.val) (multiple q i.2.val)
private def good (a : 𝕍) : Bool := a.elim true fun z => decide (z.2 ^ 2 = z.1 ^ 3 + 11)
/-- Line divided by the vertical line through the sum, on the domain of evaluation. -/
@[expose] public def chord (U V T : Option (𝕜 × 𝕜)) : Option 𝕜 := do
  let (x, y) ← U; let (z, w) ← V; let (a, b) ← T
  if x = z ∧ y = -w then return a - x
  let m := if x = z then 3 * x ^ 2 / (2 * y) else (w - y) / (z - x)
  let v := m ^ 2 - x - z
  if a = v then none else some ((b - y - m * (a - x)) / (a - v))
/-- The fifth Miller function evaluated along the addition chain one, two, four, five. -/
@[expose] public def mill (U T : 𝕍) : Option 𝕜 := do
  let U₂ := plus U U; let U₄ := plus U₂ U₂
  let x ← chord U U T; let y ← chord U₂ U₂ T; let z ← chord U₄ U T
  return x ^ 2 * y * z
/-- The shifted divisor quotient of the two fifth Miller functions. A missing value means that
one of the intermediate evaluations hits a pole or a zero in the denominator. For the zero
point the divisor is zero and the pairing with every point is one. -/
@[expose] public def shifted (U V T : Option (ZMod 31 × ZMod 31)) : Option (ZMod 31) := do
  if U.isNone || V.isNone then return 1
  let n ← mill V T
  let m ← mill U (plus V (neg T))
  let d ← mill U (neg T)
  let e ← mill V (plus U T)
  if d * e = 0 then none else some (n * m / (d * e))
private def det (u v : Fin 5 × Fin 5) : ℕ := (u.1 * v.2 - u.2 * v.1).val
private def value (u v : Fin 5 × Fin 5) : 𝕜 := 8 ^ det u v
private lemma gridInj (u v : Fin 5 × Fin 5) : grid u = grid v → u = v :=
  (by decide +kernel : ∀ u v : Fin 5 × Fin 5, grid u = grid v → u = v) u v
private lemma onGrid (z : 𝕍) (h : good z) : ∃ i, grid i = z :=
  (by decide +kernel : ∀ z : 𝕍, good z → ∃ i, grid i = z) z h
private def correct (a : Fin 5 × Fin 5) := ∀ b : Fin 5 × Fin 5,
    (∃ t : Fin 5 × Fin 5, shifted (grid a) (grid b) (grid t) = some (value a b)) ∧
    ∀ t : Fin 5 × Fin 5, ∀ v ∈ shifted (grid a) (grid b) (grid t), v = value a b
private instance decCorrect (a : Fin 5 × Fin 5) : Decidable (correct a) := by
  unfold correct; infer_instance
private lemma cert00 : correct (0, 0) := by decide +kernel
private lemma cert01 : correct (0, 1) := by decide +kernel
private lemma cert02 : correct (0, 2) := by decide +kernel
private lemma cert03 : correct (0, 3) := by decide +kernel
private lemma cert04 : correct (0, 4) := by decide +kernel
private lemma cert10 : correct (1, 0) := by decide +kernel
private lemma cert11 : correct (1, 1) := by decide +kernel
private lemma cert12 : correct (1, 2) := by decide +kernel
private lemma cert13 : correct (1, 3) := by decide +kernel
private lemma cert14 : correct (1, 4) := by decide +kernel
private lemma cert20 : correct (2, 0) := by decide +kernel
private lemma cert21 : correct (2, 1) := by decide +kernel
private lemma cert22 : correct (2, 2) := by decide +kernel
private lemma cert23 : correct (2, 3) := by decide +kernel
private lemma cert24 : correct (2, 4) := by decide +kernel
private lemma cert30 : correct (3, 0) := by decide +kernel
private lemma cert31 : correct (3, 1) := by decide +kernel
private lemma cert32 : correct (3, 2) := by decide +kernel
private lemma cert33 : correct (3, 3) := by decide +kernel
private lemma cert34 : correct (3, 4) := by decide +kernel
private lemma cert40 : correct (4, 0) := by decide +kernel
private lemma cert41 : correct (4, 1) := by decide +kernel
private lemma cert42 : correct (4, 2) := by decide +kernel
private lemma cert43 : correct (4, 3) := by decide +kernel
private lemma cert44 : correct (4, 4) := by decide +kernel
private lemma certRow (a : Fin 5 × Fin 5) : correct a := by
  rcases a with ⟨i, j⟩; fin_cases i <;> fin_cases j
  · exact cert00
  · exact cert01
  · exact cert02
  · exact cert03
  · exact cert04
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
private lemma found (P : curve.toAffine.Point) : ∃ i, grid i = coords P := by
  apply onGrid; cases P with
  | zero => rfl
  | some x y h => change decide (y ^ 2 = x ^ 3 + 11) = true; apply decide_eq_true
                  simpa [Affine.equation_iff, curve] using h.1
private noncomputable def curvePoint (x y : ZMod 31) (h : y ^ 2 = x ^ 3 + 11) :
    curve.toAffine.Point :=
  Affine.Point.mk (by simpa [Affine.equation_iff, curve] using h)
private lemma pointCoords (x y : ZMod 31) (h : y ^ 2 = x ^ 3 + 11) : coords (curvePoint x y
    h) = some (x, y) := rfl
private def fibers (v : ZMod 31) := (Finset.univ.filter fun z : (Fin 5 × Fin 5) × (Fin 5 ×
    Fin 5) => value z.1 z.2 = v).card
end FifthPairing
open FifthPairing
open WeierstrassCurve

/-- **The fifth Weil pairing on a curve over the field of thirty-one elements.**
On $y^2=x^3+11$, the points $P=(2,9)$ and $Q=(3,10)$ are a basis of the full group of
25 rational points. The fifth Weil pairing of $aP+bQ$ with $cP+dQ$ equals $8^{ad-bc}$.
Among ordered pairs, 145 give one and 120 give each of $8,2,16,4$; no other values occur.
Here the pairing is computed by the displaced-divisor formula of Lemma 23.26. Every pair
admits a displacement on this curve, and every defined quotient gives the same value.
At $P,Q$ the signed ratio is $-10/22=8$; the shift $(6,17)$ independently gives
$(19\cdot26)/(28\cdot13)=8$.

Source: Andrew Sutherland, MIT 18.783 Elliptic Curves, Spring 2021,
Lecture 23, Lemma 23.26, Corollary 23.27 and Warning 23.28, p. 12,
<https://math.mit.edu/classes/18.783/2021/LectureNotes23.pdf#page=12>. The curve, basis,
evaluations and all fiber sizes are derived here. -/
public theorem fifth_weil_pairing_on_twenty_five_points_over_thirty_one :
    let W := FifthPairing.curve
    ∃ P Q : W.toAffine.Point, FifthPairing.coords P = some (2, 9) ∧ FifthPairing.coords Q =
        some (3, 10) ∧
      5 • P = 0 ∧ 5 • Q = 0 ∧
      let f (u : Fin 5 × Fin 5) := u.1.val • P + u.2.val • Q
      Function.Bijective f ∧ Nat.card W.toAffine.Point = 25 ∧
      ∃ pairing : W.toAffine.Point → W.toAffine.Point → ZMod 31,
        (∀ u v, pairing (f u) (f v) = 8 ^ ((u.1 * v.2 - u.2 * v.1).val)) ∧
        (∀ A B, (∃ T, FifthPairing.shifted (FifthPairing.coords A) (FifthPairing.coords B)
          (FifthPairing.coords T) = some (pairing A B)) ∧
          ∀ T z, FifthPairing.shifted (FifthPairing.coords A) (FifthPairing.coords B)
            (FifthPairing.coords T) = some z → z = pairing A B) ∧
        pairing P Q = 8 ∧ orderOf (8 : ZMod 31) = 5 ∧
        (∀ z : ZMod 31, Nat.card {ab : W.toAffine.Point × W.toAffine.Point // pairing ab.1
            ab.2 = z} =
          if z = 1 then 145 else if z ∈ ([8, 2, 16, 4] : List (ZMod 31)) then 120 else 0) ∧
        FifthPairing.mill (some (2, 9)) (some (3, 10)) = some 10 ∧
        FifthPairing.mill (some (3, 10)) (some (2, 9)) = some 22 ∧
        let p := some ((2, 9) : ZMod 31 × ZMod 31)
        let q := some ((3, 10) : ZMod 31 × ZMod 31)
        let t := some ((6, 17) : ZMod 31 × ZMod 31)
        ((-10 / 22 : ZMod 31) = 8 ∧ FifthPairing.mill q t = some 19 ∧
          FifthPairing.mill p (FifthPairing.plus q (FifthPairing.neg t)) = some 26 ∧
          FifthPairing.mill p (FifthPairing.neg t) = some 28 ∧
          FifthPairing.mill q (FifthPairing.plus p t) = some 13) ∧
        FifthPairing.shifted (some (2, 9)) (some (3, 10)) (some (6, 17)) = some 8 := by
  let P := curvePoint 2 9 (by decide); let Q := curvePoint 3 10 (by decide)
  let f (u : Fin 5 × Fin 5) := u.1.val • P + u.2.val • Q
  have fm (u) : coords (f u) = grid u := by dsimp only [f]; rw [addLaw, mulLaw, mulLaw]; rfl
  have bi : Function.Bijective f := ⟨fun x y h => gridInj _ _ ((fm x).symm.trans ((congrArg
      coords h).trans (fm y))), fun A => by
    obtain ⟨u, h⟩ := found A; exact ⟨u, inject ((fm u).trans h)⟩⟩
  let e := Equiv.ofBijective f bi
  let wp (A B : curve.toAffine.Point) := value (e.symm A) (e.symm B)
  have comp (u v) : wp (f u) (f v) = value u v := by
    change value (e.symm (e u)) (e.symm (e v)) = _; simp
  have p5 : 5 • P = 0 := inject ((mulLaw P 5).trans (by change multiple p 5 = none; decide +kernel))
  have q5 : 5 • Q = 0 := inject ((mulLaw Q 5).trans (by change multiple q 5 = none; decide +kernel))
  refine ⟨P, Q, rfl, rfl, p5, q5, bi, (Nat.card_congr e.symm).trans (by simp), wp, comp,
    ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro A B; obtain ⟨u, rfl⟩ := bi.2 A; obtain ⟨v, rfl⟩ := bi.2 B
    rw [fm, fm, comp]; obtain ⟨⟨i, h⟩, all⟩ := certRow u v
    refine ⟨⟨f i, by rwa [fm]⟩, ?_⟩
    intro T z hz; obtain ⟨t, rfl⟩ := bi.2 T; rw [fm] at hz; exact all _ _ hz
  · have a := comp (1, 0) (0, 1)
    simpa [f, show value (1, 0) (0, 1) = 8 by decide +kernel] using a
  · have primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide +kernel : (8 : ZMod 31) ^ 5 = 1) (by decide)
  · intro z; classical
    have eq := (e.prodCongr e).subtypeEquiv
      (p := fun ab => value ab.1 ab.2 = z) (q := fun ab => wp ab.1 ab.2 = z) (fun ab => by
        change value ab.1 ab.2 = z ↔ wp (f ab.1) (f ab.2) = z
        rw [comp])
    rw [←Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (by decide +kernel : ∀ z : ZMod 31, fibers z = if z = 1 then 145 else if z ∈
        ([8, 2, 16, 4] : List (ZMod 31)) then 120 else 0) z
end MetaMathlibExt
