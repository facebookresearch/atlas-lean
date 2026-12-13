/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# Finite layers of two quadratic Iwasawa modules
-/
namespace QuadraticIwasawaCoinvariants
open QuadraticAlgebra
private def r (b : Bool) : ℕ :=
  if b then 2 else 1

private abbrev A (R : Type*) [CommRing R] (b : Bool) :=
  QuadraticAlgebra R (-(3 + 3 ^ r b)) (-3)

private def t {R : Type*} [CommRing R] (b : Bool) : A R b :=
  QuadraticAlgebra.omega

private def w {R : Type*} [CommRing R] (b : Bool) (n : ℕ) : A R b :=
  (1 + t b) ^ (3 ^ n) - 1

private lemma start {R : Type*} [CommRing R] (b : Bool) :
    w (R := R) b 1 = -(3 ^ r b) * t b := by
  cases b <;> ext <;> norm_num [w, t, r, pow_succ, QuadraticAlgebra.omega]

private lemma factor {R : Type*} [CommRing R] (b : Bool)
    (unit : ∀ z : R, IsUnit (1 + 3 * z)) (n : ℕ) :
    ∃ u : A R b, IsUnit u ∧ w b (n + 1) = 3 ^ (r b + n) * t b * u := by
  have near (z : A R b) : IsUnit (1 + 3 * z) := by
    apply isUnit_iff_norm_isUnit.mpr
    convert
      unit
        (2 * z.re + 3 * z.re ^ 2 - 3 * z.im * (1 + 3 * z.re) +
          (3 + 3 ^ r b) * 3 * z.im ^ 2) using
      1
    rw [norm_def]; simp; ring
  induction n with
  | zero => exact ⟨-1, isUnit_one.neg, by rw [start]; ring⟩
  | succ n ih =>
    obtain ⟨u, hu, h⟩ := ih; let a : A R b := 3 ^ (r b + n - 1) * t b * u
    have z : 3 ^ (r b + n) * t b * u = 3 * a := by
      have k : r b + n - 1 + 1 = r b + n := by cases b <;> dsimp [r] <;> omega
      have e := congrArg (fun k : ℕ => (3 : A R b) ^ k) k; rw [pow_succ] at e; dsimp [a]
      linear_combination t b * u * e.symm
    have eq : (1 + t b : A R b) ^ (3 ^ (n + 1)) = 1 + 3 * a := by
      have e := h.trans z
      dsimp [w] at e; linear_combination e
    refine ⟨u * (1 + 3 * (a + a ^ 2)), hu.mul (near _), ?_⟩; unfold w
    rw [pow_succ (3 : ℕ) (n + 1), pow_mul, eq, ← Nat.add_assoc,
      pow_succ (3 : A R b) (r b + n)]
    linear_combination (3 + 9 * (a + a ^ 2)) * (-z)

private def unitC {R : Type*} [CommRing R] (b : Bool) : R :=
  if b then 4 else 2

private lemma changeCoords {R : Type*} [CommRing R] (b : Bool)
    (unit : ∀ z : R, IsUnit (1 + 3 * z)) (a : ℕ) (v : A R b) :
    3 ^ a * t b ∣ v ↔ (3 : R) ^ (a + 1) ∣ v.re ∧ (3 : R) ^ a ∣ v.im := by
  let c := unitC (R := R) b
  have eq : -(3 + 3 ^ r b : R) = 3 * (-c) := by cases b <;> norm_num [c, unitC, r]
  have hc : IsUnit (-c) := by
    cases b
    · convert unit (-1) using 1; norm_num [c, unitC]
    · convert (unit 1).neg using 1; norm_num [c, unitC]
  have coords (x y : R) :
    3 ^ a * t b * (⟨x, y⟩ : A R b) = ⟨3 ^ (a + 1) * (-c) * y, 3 ^ a * (x - 3 * y)⟩ := by
    rw [mul_comm (3 ^ a) (t b),
      show (3 : A R b) ^ a = algebraMap R _ ((3 : R) ^ a) by rw [map_pow, map_ofNat], t,
      omega_mul_algebraMap_mul_mk]
    apply QuadraticAlgebra.ext
    · dsimp; rw [eq, pow_succ]; ring
    · dsimp; ring
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩; rw [coords]; exact ⟨⟨-c * y, by dsimp; ring⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; obtain ⟨d, hd⟩ := (hc.dvd : -c ∣ x)
    refine ⟨⟨y + 3 * d, d⟩, ?_⟩; rw [coords]
    ext <;> dsimp <;>
      first
      | rw [hx, hd]; ring
      | rw [hy]; ring

private def exponent (b : Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else r b + (n - 1)

private lemma normal {R : Type*} [CommRing R] (b : Bool)
    (unit : ∀ z : R, IsUnit (1 + 3 * z)) (n : ℕ) (v : A R b) :
    w b n ∣ v ↔ (3 : R) ^ (exponent b n + 1) ∣ v.re ∧ (3 : R) ^ (exponent b n) ∣ v.im := by
  cases n with
  | zero =>
    simpa only [w, exponent, pow_zero, pow_one, ite_true, add_sub_cancel_left,
      one_mul] using changeCoords b unit 0 v
  | succ n =>
    obtain ⟨u, hu, h⟩ := factor b unit n; rw [h, hu.mul_right_dvd]
    exact changeCoords b unit _ _

private lemma padicUnit (z : ℤ_[3]) : IsUnit (1 + 3 * z) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  simp [show (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) 3 = 0 by rw [map_ofNat]; decide]

private lemma finiteUnit (e : ℕ) (z : ZMod (3 ^ e)) : IsUnit (1 + 3 * z) := by
  apply IsNilpotent.isUnit_one_add; refine ⟨e, ?_⟩
  rw [mul_pow, show (3 : ZMod (3 ^ e)) ^ e = 0 by
  norm_cast; exact ZMod.natCast_self _]
  simp

private lemma truncate (e a : ℕ) (v : ZMod (3 ^ e)) :
    (3 : ZMod (3 ^ e)) ^ a ∣ v ↔ (3 : ZMod (3 ^ e)) ^ (min a e) ∣ v := by
  rcases le_total a e with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have z : (3 : ZMod (3 ^ e)) ^ e = 0 := by norm_cast; exact ZMod.natCast_self _
    rw [show (3 : ZMod (3 ^ e)) ^ a = 0 by
        rw [← Nat.sub_add_cancel h, pow_add, z, mul_zero],
      z]

/-- **Coinvariants of two quadratic Iwasawa modules.**
Let $r=1$ or $2$, let $F_r(T)=T^2+3T+3+3^r$, and form the free quadratic algebra
$A_r=\mathbf Z_3[T]/(F_r)$. The polynomials have constant terms $6$ and $12$.
Both are monic and reduce to $T^2$ modulo three, so $\mu=0$ and $\lambda=2$.
At level $n$, quotient by $\kappa_n=(1+T)^{3^n}-1$. At level zero the quotient
has order three. At positive levels put $a=r+n-1$. In the constant and linear
coordinates, the image of multiplication by $\kappa_n$ is exactly
$3^{a+1}\mathbf Z_3\oplus3^a\mathbf Z_3$. Thus the elementary divisors are
$3^a$ and $3^{a+1}$: at level four they are $81,243$ for $r=1$ and
$243,729$ for $r=2$. With coefficients modulo $3^e$ each exponent is replaced
by its minimum with $e$. These are module coinvariants, not class groups.

The identity $\kappa_1=-3^r T$ explains why the two answers differ.
If $\kappa_n=3z$, then $\kappa_{n+1}=3\kappa_n(1+3z+3z^2)$, with unit last factor.
Finally $T(x+yT)=-(3+3^r)y+(x-3y)T$, so already its image has elementary
divisors $1,3$.

Source: posed as exercises in R. Harron, [p-adic L-functions: the known and unknown](https://swc-math.github.io/aws/2018/2018HarronProblems.pdf#page=2),
Problem 1.2(ii)–(iv), p. 2. See also R. Sharifi, [Modular curves and cyclotomic fields](https://swc-math.github.io/aws/2018/2018SharifiNotes.pdf#page=17),
Definitions 2.3.4 and 2.3.7, p. 17. The polynomials and their exact finite
coinvariants are derived here from the finite-layer construction. -/
public theorem coinvariants_of_two_near_cyclotomic_quadratic_iwasawa_modules :
    let exp (r n : ℕ) := if n = 0 then 0 else r + (n - 1)
    let A (R : Type) [CommRing R] (r : ℕ) := QuadraticAlgebra R (-(3 + 3 ^ r)) (-3)
    ∀ r : ℕ,
      r = 1 ∨ r = 2 →
        (∀ n : ℕ,
            ∀ v : A ℤ_[3] r,
              ((1 + (QuadraticAlgebra.omega : A ℤ_[3] r)) ^ (3 ^ n) - 1) ∣ v ↔
                (3 : ℤ_[3]) ^ (exp r n + 1) ∣ v.re ∧ (3 : ℤ_[3]) ^ (exp r n) ∣ v.im) ∧
          (∀ e n : ℕ,
            ∀ v : A (ZMod (3 ^ e)) r,
              ((1 + (QuadraticAlgebra.omega : A (ZMod (3 ^ e)) r)) ^ (3 ^ n) - 1) ∣ v ↔
                (3 : ZMod (3 ^ e)) ^ (min (exp r n + 1) e) ∣ v.re ∧
                  (3 : ZMod (3 ^ e)) ^ (min (exp r n) e) ∣ v.im) := by
  intro exp A ri hr
  obtain ⟨b, rfl⟩ : ∃ b : Bool, r b = ri :=
    hr.elim (fun e => ⟨false, e.symm⟩) (fun e => ⟨true, e.symm⟩)
  constructor
  · exact normal b padicUnit
  · intro e n v
    exact (normal b (finiteUnit e) n v).trans (and_congr (truncate ..) (truncate ..))


end QuadraticIwasawaCoinvariants
