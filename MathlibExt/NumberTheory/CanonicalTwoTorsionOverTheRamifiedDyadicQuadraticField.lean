/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic

/-!
# Dyadic coordinates of a canonical point and its modular parameter
-/
namespace DyadicCanonicalPoint
private instance instResiduePrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private abbrev R :=
  ZMod (2 ^ 20)

private abbrev O :=
  QuadraticAlgebra R 2 0

private def u : O :=
  QuadraticAlgebra.omega

private def residue (a : O) : ZMod 2 :=
  ZMod.castHom (show 2 ∣ 2 ^ 20 by decide) _ a.re

private def r : O →+* ZMod 2 where
  toFun := residue
  map_one' := by decide
  map_zero' := by decide
  map_add' x y := by unfold residue; rw [QuadraticAlgebra.re_add, map_add]
  map_mul' x
    y := by
    unfold residue
    rw [QuadraticAlgebra.re_mul, map_add, map_mul, map_mul, map_mul, map_ofNat]; norm_num
    exact Or.inl (Or.inl (by decide))

private lemma unit {a : O} (ha : r a ≠ 0) : IsUnit a := by
  apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  rw [← ZMod.natCast_zmod_val (QuadraticAlgebra.norm a), ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right; rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
  intro hd
  have e :
    (ZMod.castHom (show 2 ∣ 2 ^ 20 by decide) (ZMod 2)) (QuadraticAlgebra.norm a) = 0 := by
    change ((QuadraticAlgebra.norm a).val : ZMod 2) = 0
    exact (ZMod.natCast_eq_zero_iff ..).mpr hd
  rw [QuadraticAlgebra.norm_def, map_sub, map_add, map_mul, map_mul, map_mul, map_mul,
    map_mul, map_zero, map_ofNat] at e
  change ((a.re.val : ZMod 2) * (a.re.val : ZMod 2) + 0 * _ * _ - 2 * _ * _) = 0 at e
  apply ha; change (a.re.val : ZMod 2) = 0; have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2] at e; simpa [mul_eq_zero] using e

private def T : O :=
  ⟨137769, 534974⟩

private def Y : O :=
  ⟨910807, 513601⟩

private def J : O :=
  ⟨751497, 189280⟩

private def H : O :=
  ⟨329861, 235936⟩

private def f (x : O) : O :=
  x ^ 3 + x ^ 2 + (2 * u - 4) * x + 2

private def g (t x : O) : O :=
  (1 + 4 * x) ^ 3 - t * x

private lemma examples :
    f T = 0 ∧
      Y = -T - u ∧
        (101 - 98 * u) * J = (13 - 6 * u) ^ 3 ∧
          g J H = 0 ∧ r T = 1 ∧ r H = 1 ∧ r J = 1 ∧ r (101 - 98 * u) = 1 ∧ r u = 0 :=
  by decide +kernel

private lemma tUnique (x : O) (hx : r x = 1) (zero : f x = 0) : x = T := by
  let k := x ^ 2 + x * T + T ^ 2 + x + T + (2 * u - 4)
  have e : (x - T) * k = 0 := by
    have z := examples.1; unfold f at zero z; dsimp [k]
    linear_combination zero - z
  have h : r k = 1 := by
    dsimp [k]
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hx, examples.2.2.2.2.1,
      examples.2.2.2.2.2.2.2.2]
    decide
  exact
    sub_eq_zero.mp
      ((unit (by rw [h]; decide : r k ≠ 0)).mul_left_inj.mp (e.trans (zero_mul k).symm))

private lemma hUnique (x : O) (zero : g J x = 0) : x = H := by
  let k := 64 * (x ^ 2 + x * H + H ^ 2) + 48 * (x + H) + 12 - J
  have e : (x - H) * k = 0 := by
    have z := examples.2.2.2.1; unfold g at zero z
    dsimp [k]; linear_combination zero - z
  have h : r k ≠ 0 := by
    dsimp [k]
    simp only [map_sub, map_add, map_mul, map_ofNat, examples.2.2.2.2.2.2.1]
    reduce_mod_char; decide
  exact sub_eq_zero.mp ((unit h).mul_left_inj.mp (e.trans (zero_mul k).symm))

private lemma invs {K : Type*} [Field K] [CharZero K] (s : K) (hs : s ^ 2 = 2) :
    let b2 := s ^ 2
    let b4 := s - 2
    let b6 : K := 1
    let b8 := s - 1
    let c4 := b2 ^ 2 - 24 * b4
    let D := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    c4 = 52 - 24 * s ∧
      D = 101 - 98 * s ∧
        (∀ x y : K,
          2 * y + s * x + 1 = 0 →
            (y ^ 2 + s * x * y + y = x ^ 3 - x ↔
              (2 * x) ^ 3 + (2 * x) ^ 2 + (2 * s - 4) * (2 * x) + 2 = 0)) := by
  dsimp; refine ⟨by rw [hs]; ring, ?_, ?_⟩
  · linear_combination (9 * s - 18 - (s - 1) * (s ^ 2 + 2) - 8 * (s - 6)) * hs
  · intro x y e; constructor <;> intro h
    · linear_combination -8 * h + (4 * y + 2 * s * x + 2) * e - 2 * x ^ 2 * hs
    · linear_combination -h / 8 + ((2 * y + s * x + 1) / 4) * e - x ^ 2 * hs / 4

/-- **A dyadic canonical point and its level-two parameter.**
Put $u^2=2$ and take $E:y^2+uxy+y=x^3-x$ over $\mathbf Q_2(u)$. If $P$ generates the
canonical subgroup of order two, put $X=2x(P)$, $Y=2uy(P)$, $J=j(E)/64$ and
$H=64\Delta(2\tau)/\Delta(\tau)$ on the branch through that subgroup. In
$\mathbf Z_2[u]/2^{20}$ the values are
$X=137769+534974u$, $Y=910807+513601u$, $J=751497+189280u$ and $H=329861+235936u$.

The two-torsion negation law gives $Y=-X-u$ and
$X^3+X^2+(2u-4)X+2=0$. Normalize $v(2)=1$. The Newton polygon gives one root of
valuation zero and two of valuation $1/2$ for $X$. Thus the unique unit root gives
the point of smallest abscissa valuation, which is the canonical point by the
subgroup criterion. Its reduction modulo $u$ is one and its derivative is a unit.
The invariants are $c_4=52-24u$, $\Delta=101-98u$ and
$J=(13-6u)^3/(101-98u)$. The modular equation on the canonical section becomes
$(1+4H)^3=JH$. Its linear coefficient is a unit modulo $u$.
Hensel's lemma identifies the lifts in the complete ring; the values and their
uniqueness are checked in the finite quotient.

Source: posed as exercises in F. Calegari, [Congruences between modular forms](https://swc-math.github.io/aws/2013/2013CalegariLectureNotes.pdf#page=28),
Exercises 3.0.5 and 3.2.3, pp. 28 and 30. The curve and canonical branch are from
the exercises. The precision and the integral-coordinate calculations are derived here. -/
public theorem canonical_two_torsion_over_the_ramified_dyadic_quadratic_field :
    let R := ZMod (2 ^ 20)
    let O := QuadraticAlgebra R 2 0
    let u : O := QuadraticAlgebra.omega
    let f (x : O) := x ^ 3 + x ^ 2 + (2 * u - 4) * x + 2
    let g (j x : O) := (1 + 4 * x) ^ 3 - j * x
    let t : O := ⟨137769, 534974⟩
    let y : O := ⟨910807, 513601⟩
    let j : O := ⟨751497, 189280⟩
    let h : O := ⟨329861, 235936⟩
    (∀ (K : Type) [Field K] [CharZero K] (s : K),
        s ^ 2 = 2 →
          let b2 := s ^ 2
          let b4 := s - 2
          let b6 : K := 1
          let b8 := s - 1
          b2 ^ 2 - 24 * b4 = 52 - 24 * s ∧
            -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6 = 101 - 98 * s ∧
              ∀ x y : K,
                2 * y + s * x + 1 = 0 →
                  (y ^ 2 + s * x * y + y = x ^ 3 - x ↔
                    (2 * x) ^ 3 + (2 * x) ^ 2 + (2 * s - 4) * (2 * x) + 2 = 0)) ∧
      (f t = 0 ∧ y = -t - u ∧ (101 - 98 * u) * j = (13 - 6 * u) ^ 3 ∧ g j h = 0) ∧
        (∀ x : O, x.re.val % 2 = 1 → (f x = 0 ↔ x = t)) ∧
          (∀ k : O, (101 - 98 * u) * k = (13 - 6 * u) ^ 3 ↔ k = j) ∧
            ∀ x : O, g j x = 0 ↔ x = h := by
  intro R O u f g t y j h
  refine
    ⟨fun K _ _ => @invs K _ _,
      ⟨examples.1, examples.2.1, examples.2.2.1, examples.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro x hx; constructor
    · intro z; apply tUnique x _ z; change (x.re.val : ZMod 2) = 1
      apply ZMod.val_injective; exact hx
    · rintro rfl; exact examples.1
  · intro k; constructor
    · intro z
      apply
        (unit (a := 101 - 98 * DyadicCanonicalPoint.u)
            (by rw [examples.2.2.2.2.2.2.2.1]; decide)).mul_right_inj.mp
      exact z.trans examples.2.2.1.symm
    · rintro rfl; exact examples.2.2.1
  · intro x; exact ⟨hUnique x, fun e => e ▸ examples.2.2.2.1⟩


end DyadicCanonicalPoint
