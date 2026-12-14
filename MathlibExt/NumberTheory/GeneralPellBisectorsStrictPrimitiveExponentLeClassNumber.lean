/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.QuadraticAlgebra


/-!
# Strictly primitive exponents and the class number

This module defines primes with strictly primitive representations and their least positive
exponents. For a squarefree integer $d > 1$ congruent to $2$ or $3$ modulo $4$, the strictly
primitive exponent is bounded by the class number of a quadratic number field containing a
square root of $d$. For odd primes, coprimality with the conjugate gives an ideal power, and the
order of its ideal class supplies a bounded principal power. The prime $2$ is treated modulo $4$.
It also records the basic properties of the exponent and the example $d = 2$, $p = 7$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Corollary 1.
-/

namespace MetaMathlibExt

@[expose] public section

open Classical in
/-- **Primes with strictly primitive representations.** For an integer $d$, $S(d)$ is the set of
primes $p$ for which there is an integer $l > 0$ such that $|x^2 - d y^2| = p^l$ has a strictly
primitive integral solution, that is, integers $x, y$ with $x$ and $d y$ coprime.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-thm-8`). -/
def strictPrimitivePrimes (d : ℤ) : Set ℕ :=
  {p | p.Prime ∧ ∃ l : ℕ, 0 < l ∧ ∃ x y : ℤ,
    IsCoprime x (d * y) ∧ |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l}

open Classical in
/-- **Strictly primitive exponent.** Let $d$ be an integer and $p$ a natural number, and let
$S(d)$ be the set of primes $q$ for which $|x^2 - d y^2| = q^l$ has a strictly primitive integral
solution (integers $x, y$ with $x$ and $d y$ coprime) for some integer $l > 0$. If $p \in S(d)$,
then $l_p$ is the least integer $l > 0$ such that $|x^2 - d y^2| = p^l$ has a strictly primitive
integral solution; if $p \notin S(d)$, then $l_p = 0$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
noncomputable def strictPrimitiveExponent (d : ℤ) (p : ℕ) : ℕ :=
  if h : p ∈ strictPrimitivePrimes d then Nat.find h.2 else 0

private noncomputable def integralCoordinates (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (hd4 : d % 4 = 2 ∨ d % 4 = 3) (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = d) :
    QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] NumberField.RingOfIntegers K := by
  have hdisc : ¬ IsSquare (QuadraticAlgebra.discr (d : ℚ) 0) := by
    intro h
    obtain ⟨r, hr⟩ := h
    have hdsq : IsSquare (d : ℚ) := ⟨r / 2, by
      simp only [QuadraticAlgebra.discr_def, zero_pow two_ne_zero, zero_add] at hr
      linarith [sq_nonneg (r / 2)]⟩
    obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hdsq
    have hu : IsUnit z := hsq z ⟨1, by simp [hz]⟩
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h] at hz <;> omega
  letI : Fact (¬ IsSquare (QuadraticAlgebra.discr (d : ℚ) 0)) := ⟨hdisc⟩
  have hroot : s * s = (d : ℚ) • (1 : K) + (0 : ℚ) • s := by
    simpa [pow_two, Algebra.smul_def] using hs
  let f : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨s, hroot⟩
  have hf : Function.Surjective f := by
    change Function.Surjective f.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj f.injective, QuadraticAlgebra.finrank_eq_two, hK]
  let e := AlgEquiv.ofBijective f ⟨f.injective, hf⟩
  have hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr d 0) := by
    simpa [QuadraticAlgebra.discr_def] using Int.isFundamentalDiscr_four_mul.mpr ⟨hsq, hd4⟩
  change QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] integralClosure ℤ K
  exact (QuadraticAlgebra.Int.algEquivIntegralClosure hfund).trans
    (e.restrictScalars ℤ).mapIntegralClosure

private theorem primitive_of_conjugate_coprime (d : ℤ) (z : QuadraticAlgebra ℤ d 0)
    (hz : IsCoprime z (star z)) : IsCoprime z.re (d * z.im) := by
  obtain ⟨u, v, huv⟩ := hz
  refine ⟨u.re + v.re, u.im - v.im, ?_⟩
  have h := congrArg QuadraticAlgebra.re huv
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero,
    QuadraticAlgebra.re_one] at h
  linear_combination h

private theorem conjugate_coprime (d : ℤ) (p l : ℕ) (hp : Odd p)
    (x y : ℤ) (hxy : IsCoprime x (d * y))
    (hnorm : |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l) :
    IsCoprime (⟨x, y⟩ : QuadraticAlgebra ℤ d 0) (star ⟨x, y⟩) := by
  obtain ⟨u, v, huv⟩ := hxy
  have hc : IsCoprime (2 : ℤ) ((p : ℤ) ^ l) :=
    (Int.isCoprime_two_left.mpr (by exact_mod_cast hp)).pow_right
  obtain ⟨a, b, hab⟩ := hc
  rcases abs_eq_abs.mp (hnorm.trans (abs_of_nonneg (by positivity)).symm) with hn | hn
  · refine ⟨(a : QuadraticAlgebra ℤ d 0) * ⟨u, v⟩ + b * star ⟨x, y⟩,
      (a : QuadraticAlgebra ℤ d 0) * ⟨u, -v⟩, ?_⟩
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · linear_combination 2 * a * huv + hab + b * hn
    · ring
  · refine ⟨(a : QuadraticAlgebra ℤ d 0) * ⟨u, v⟩ - b * star ⟨x, y⟩,
      (a : QuadraticAlgebra ℤ d 0) * ⟨u, -v⟩, ?_⟩
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · linear_combination 2 * a * huv + hab - b * hn
    · ring

open scoped nonZeroDivisors in
private theorem bounded_odd (d : ℤ) (K : Type*) [Field K] [NumberField K]
    (e : QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] NumberField.RingOfIntegers K)
    (p l : ℕ) (hp : Odd p) (hp0 : p ≠ 0) (hl : 0 < l) (x y : ℤ)
    (hxy : IsCoprime x (d * y)) (hnorm : |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l) :
    ∃ n : ℕ, 0 < n ∧ n ≤ NumberField.classNumber K ∧
      ∃ u v : ℤ, IsCoprime u (d * v) ∧ |u ^ 2 - d * v ^ 2| = (p : ℤ) ^ n := by
  classical
  let z : QuadraticAlgebra ℤ d 0 := ⟨x, y⟩
  let α := e z
  let σ : NumberField.RingOfIntegers K ≃ₐ[ℤ] NumberField.RingOfIntegers K :=
    e.symm.trans (QuadraticAlgebra.starAlgEquiv.trans e)
  have hα : IsCoprime α (σ α) := by
    simpa [α, σ, z] using (conjugate_coprime d p l hp x y hxy hnorm).map e.toRingHom
  have hnormz : |QuadraticAlgebra.norm z| = (p : ℤ) ^ l := by
    simpa [z, QuadraticAlgebra.norm_def, pow_two, mul_assoc] using hnorm
  have hmul : α * σ α = ((QuadraticAlgebra.norm z : ℤ) : NumberField.RingOfIntegers K) := by
    simp only [σ, α, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
      QuadraticAlgebra.starAlgEquiv_apply]
    change e z * e (star z) = _
    rw [← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, e.commutes]
    rfl
  let A : Ideal (NumberField.RingOfIntegers K) := Ideal.span {α}
  let B : Ideal (NumberField.RingOfIntegers K) := Ideal.span {σ α}
  have hAB : IsCoprime A B := (Ideal.isCoprime_span_singleton_iff _ _).mpr hα
  have hprod : A * B = (Ideal.span {(p : NumberField.RingOfIntegers K)}) ^ l := by
    rw [Ideal.span_singleton_pow]
    change Ideal.span {α} * Ideal.span {σ α} = _
    rw [Ideal.span_singleton_mul_span_singleton, hmul]
    rcases abs_eq_abs.mp (hnormz.trans (abs_of_nonneg (by positivity)).symm) with h | h
    · simp only [h, Int.cast_pow, Int.cast_natCast]
    · simp only [h, Int.cast_neg, Int.cast_pow, Int.cast_natCast, Ideal.span_singleton_neg]
  obtain ⟨I, hI⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime hAB hprod
  have hnormA : Ideal.absNorm A = p ^ l := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_eq_of_algEquiv e,
      Algebra.norm_quadraticAlgebra_apply, ← Int.natAbs_abs, hnormz]
    simp
  have hnormI : Ideal.absNorm I = p := by
    apply Nat.pow_left_injective hl.ne'
    change Ideal.absNorm I ^ l = p ^ l
    rw [← map_pow, ← hI, hnormA]
  have hI0 : I ≠ 0 := by
    intro h
    have := hnormI
    simp only [h, map_zero] at this
    exact hp0 this.symm
  let J : (Ideal (NumberField.RingOfIntegers K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
  let n := orderOf (ClassGroup.mk0 J)
  have hn : 0 < n := orderOf_pos _
  have hnle : n ≤ NumberField.classNumber K := orderOf_le_card_univ
  have hprincipal : (I ^ n).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem J.2 n)).mp
    change ClassGroup.mk0 (J ^ n) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  let := hprincipal
  obtain ⟨β, hβ⟩ := Submodule.IsPrincipal.principal (I ^ n)
  have hβ' : I ^ n = Ideal.span {β} := hβ
  have hσA : A.map σ = B := by
    simp [A, B, Ideal.map_span]
  have hcopI : IsCoprime I (I.map σ) := by
    apply (IsCoprime.pow_iff hl hl).mp
    rw [← hI, ← Ideal.map_pow, ← hI, hσA]
    exact hAB
  have hcopβ : IsCoprime β (σ β) := by
    apply (Ideal.isCoprime_span_singleton_iff _ _).mp
    have h := hcopI.pow (m := n) (n := n)
    rw [hβ', ← Ideal.map_pow, hβ'] at h
    simpa [Ideal.map_span] using h
  let w := e.symm β
  have hw : IsCoprime w (star w) := by
    simpa [w, σ] using hcopβ.map e.symm.toRingHom
  refine ⟨n, hn, hnle, w.re, w.im, primitive_of_conjugate_coprime d w hw, ?_⟩
  have hnormβ : (Algebra.norm ℤ β).natAbs = p ^ n := by
    rw [← Ideal.absNorm_span_singleton, ← hβ', map_pow, hnormI]
  have hwNorm : |QuadraticAlgebra.norm w| = (p : ℤ) ^ n := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hnormβ
    rw [Int.natCast_natAbs, Nat.cast_pow] at h
    rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e]
    simpa [w] using h
  simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using hwNorm

private theorem exponent_two (d : ℤ) (hd4 : d % 4 = 2 ∨ d % 4 = 3)
    (l : ℕ) (hl : 0 < l) (x y : ℤ) (hxy : IsCoprime x (d * y))
    (hnorm : |x ^ 2 - d * y ^ 2| = (2 : ℤ) ^ l) : l = 1 := by
  by_contra h
  have hl2 : 2 ≤ l := by omega
  have hfour : (4 : ℤ) ∣ x ^ 2 - d * y ^ 2 := by
    apply (dvd_abs _ _).mp
    rw [hnorm]
    simpa using pow_dvd_pow (2 : ℤ) hl2
  have hmod := Int.emod_eq_zero_of_dvd hfour
  rw [Int.sub_emod, Int.mul_emod, Int.sq_emod_four, Int.sq_emod_four] at hmod
  have hx0 : x % 2 = 0 := by rcases hd4 with h | h <;> rw [h] at hmod <;> omega
  have hy0 : y % 2 = 0 := by rcases hd4 with h | h <;> rw [h] at hmod <;> omega
  obtain ⟨u, v, huv⟩ := hxy
  have hm := congrArg (· % 2) huv
  simp [Int.add_emod, Int.mul_emod, hx0, hy0] at hm

/-- **The strictly primitive exponent is at most the class number.** Let $d > 1$ be a squarefree
integer with $d \equiv 2$ or $d \equiv 3 \pmod 4$, and let $K$ be a number field of degree $2$
containing a square root of $d$ (so $K \cong \mathbb{Q}(\sqrt{d})$). Let $S(d)$ be the set of
primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution ($x$ and
$d y$ coprime) for some integer $l > 0$, and for $p \in S(d)$ let $l_p$ be the least such $l$.
Then $l_p \le h_K$ for every $p \in S(d)$, where $h_K$ is the class number of $K$.

The source states this for all squarefree $d > 1$ except $d \equiv 1 \pmod 4$ with $p = 2$. For
$d \equiv 5 \pmod 8$ that is false: $\mathbb{Q}(\sqrt{37})$ has class number $1$, but $l_3 = 3$
for $d = 37$, since $8^2 - 37 \cdot 1^2 = 27$ while $|x^2 - 37 y^2| = 3$ and $|x^2 - 37 y^2| = 9$
have no strictly primitive solutions (the elements of norm $\pm 3$ and $\pm 9$ generating
primitive ideals are $(5 \pm \sqrt{37}) / 2$ and $(31 \pm 5\sqrt{37}) / 2$ times units, and all
units lie in $\mathbb{Z}[\sqrt{37}]$).

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Corollary 1
(`integers-2024-A111-cor-1`). -/
public theorem strictPrimitiveExponent_le_classNumber (d : ℤ) (hd : 1 < d)
    (hsq : Squarefree d) (hd4 : d % 4 = 2 ∨ d % 4 = 3) (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = d) (p : ℕ)
    (hp : p ∈ strictPrimitivePrimes d) :
    strictPrimitiveExponent d p ≤ NumberField.classNumber K
    := by
  classical
  obtain ⟨l, hl, x, y, hxy, hnorm⟩ := hp.2
  have hbound : ∃ n : ℕ, 0 < n ∧ n ≤ NumberField.classNumber K ∧
      ∃ u v : ℤ, IsCoprime u (d * v) ∧ |u ^ 2 - d * v ^ 2| = (p : ℤ) ^ n := by
    rcases hp.1.eq_two_or_odd' with htwo | hodd
    · subst p
      have h := exponent_two d hd4 l hl x y hxy hnorm
      exact ⟨1, Nat.one_pos, NumberField.classNumber_pos K, x, y, hxy, by simpa [h] using hnorm⟩
    · exact bounded_odd d K (integralCoordinates d hd hsq hd4 K hK s hs)
        p l hodd hp.1.ne_zero hl x y hxy hnorm
  obtain ⟨n, hn, hnle, hxy⟩ := hbound
  simp only [strictPrimitiveExponent, hp, dite_true]
  exact (Nat.find_min' hp.2 ⟨hn, hxy⟩).trans hnle

open Classical in
/-- **Vanishing of the strictly primitive exponent.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$. Let $l_p$ be the least such $l$ when
$p \in S(d)$, and $l_p = 0$ otherwise. Then $l_p = 0$ for every natural number $p \notin S(d)$,
in particular for every $p$ that is not prime.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_of_not_mem {d : ℤ} {p : ℕ} (hp : p ∉ strictPrimitivePrimes d) :
    strictPrimitiveExponent d p = 0 := by
  simp [strictPrimitiveExponent, hp]

open Classical in
/-- **The strictly primitive exponent is attained.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$; for $p \in S(d)$ let $l_p$ be the least such
$l$. Then for every $p \in S(d)$, $l_p > 0$ and $|x^2 - d y^2| = p^{l_p}$ has a strictly
primitive integral solution.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_spec {d : ℤ} {p : ℕ} (hp : p ∈ strictPrimitivePrimes d) :
    0 < strictPrimitiveExponent d p ∧ ∃ x y : ℤ, IsCoprime x (d * y) ∧
      |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ strictPrimitiveExponent d p := by
  have hl : strictPrimitiveExponent d p = Nat.find hp.2 := by simp [strictPrimitiveExponent, hp]
  rw [hl]
  exact Nat.find_spec hp.2

open Classical in
/-- **Minimality of the strictly primitive exponent.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$; for $p \in S(d)$ let $l_p$ be the least such
$l$. If $p \in S(d)$ and $l > 0$ is an integer for which $|x^2 - d y^2| = p^l$ has a strictly
primitive integral solution, then $l_p \le l$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_le {d : ℤ} {p l : ℕ} (hp : p ∈ strictPrimitivePrimes d)
    (hl : 0 < l) (h : ∃ x y : ℤ, IsCoprime x (d * y) ∧ |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l) :
    strictPrimitiveExponent d p ≤ l := by
  have he : strictPrimitiveExponent d p = Nat.find hp.2 := by simp [strictPrimitiveExponent, hp]
  rw [he]
  exact Nat.find_min' hp.2 ⟨hl, h⟩

/-- **$7$ is a strictly primitive prime for $d = 2$.** The prime $7$ belongs to $S(2)$, the set of
primes $p$ for which $|x^2 - 2 y^2| = p^l$ has a strictly primitive integral solution ($x$ and
$2 y$ coprime) for some integer $l > 0$. A witness is $3^2 - 2 \cdot 1^2 = 7$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-thm-8`). -/
theorem seven_mem_strictPrimitivePrimes_two : 7 ∈ strictPrimitivePrimes 2 :=
  ⟨by decide, 1, by norm_num, 3, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩

open Classical in
/-- **The strictly primitive exponent of 7 for d = 2.** For $d = 2$ and $p = 7$, the strictly
primitive exponent $l_7$ equals $1$: the least integer $l > 0$ such that $|x^2 - 2 y^2| = 7^l$ has
an integral solution with $x$ and $2 y$ coprime exists and equals $1$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_two_seven : strictPrimitiveExponent 2 7 = 1 := by
  have hp := seven_mem_strictPrimitivePrimes_two
  have hl : strictPrimitiveExponent 2 7 = Nat.find hp.2 := by
    simp only [strictPrimitiveExponent, hp, dite_true]
  rw [hl]
  have h1 := (Nat.find_spec hp.2).1
  have h2 : Nat.find hp.2 ≤ 1 :=
    Nat.find_min' hp.2 ⟨Nat.one_pos, 3, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩
  exact Nat.le_antisymm h2 (Nat.succ_le_of_lt h1)

end

end MetaMathlibExt
