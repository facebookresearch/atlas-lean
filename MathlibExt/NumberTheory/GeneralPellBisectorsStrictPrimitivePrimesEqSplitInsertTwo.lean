/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralPellBisectorsStrictPrimitiveExponentLeClassNumber
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.RingTheory.Ideal.Int
import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralPellBisectorsExistsStrictlyPrimitiveDvdIffSplit


/-!
# Strictly primitive primes and the split primes

For a squarefree integer `d > 1` with `d % 8 = 5`, a quadratic number field containing a
square root `s` of `d`, and a unit of its ring of integers outside `ℤ[s]`, the strictly
primitive primes are `2` together with the split primes. The outside unit gives the
representation of a power of `2`. For odd split primes, a principal ideal power gives a
generator whose cube has integral coordinates in `ℤ[s]`.

When `d % 8 = 1`, when `d % 8 = 5` and every unit lies in `ℤ[s]`, or when `d % 4 = 2`, the
strictly primitive primes are exactly the split primes. In the first case a generator of a
principal ideal power, or twice it when `p = 2`, lies in `ℤ[s]`; in the last case the ring of
integers is `ℤ[s]`. In the middle case a solution for `p = 2` would give a unit outside `ℤ[s]`.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem integral_equivalence (a b : ℤ)
    (hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b))
    (hdisc : ¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ)))
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t * t = (a : ℚ) • (1 : K) + (b : ℚ) • t) :
    ∃ e : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] NumberField.RingOfIntegers K,
      ∀ z, ((e z : NumberField.RingOfIntegers K) : K) = (z.re : K) + (z.im : K) * t := by
  let : Fact (¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ))) := ⟨hdisc⟩
  let f : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨t, ht⟩
  have hf : Function.Surjective f := by
    change Function.Surjective f.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj f.injective, QuadraticAlgebra.finrank_eq_two, hK]
  let e := AlgEquiv.ofBijective f ⟨f.injective, hf⟩
  let E : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] NumberField.RingOfIntegers K :=
    (QuadraticAlgebra.Int.algEquivIntegralClosure hfund).trans
      (e.restrictScalars ℤ).mapIntegralClosure
  refine ⟨E, ?_⟩
  intro z
  change f (QuadraticAlgebra.Int.algEquivIntegralClosure hfund z) = _
  rw [QuadraticAlgebra.Int.coe_algEquivIntegralClosure_apply]
  dsimp [f, QuadraticAlgebra.lift]
  simp [Algebra.smul_def]

private theorem half_integral_coordinates (d k : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (hk : d = 1 + 4 * k) (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = d) :
    ∃ e : QuadraticAlgebra ℤ k 1 ≃ₐ[ℤ] NumberField.RingOfIntegers K,
      ∀ z, ((e z : NumberField.RingOfIntegers K) : K) =
        (z.re : K) + (z.im : K) * ((1 + s) / 2) := by
  have hdisc : ¬ IsSquare (QuadraticAlgebra.discr (k : ℚ) (1 : ℚ)) := by
    intro h
    have hdsq : IsSquare (d : ℚ) := by
      simpa [QuadraticAlgebra.discr_def, hk] using h
    obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hdsq
    have hu : IsUnit z := hsq z ⟨1, by simp [hz]⟩
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h] at hz <;> omega
  have hroot : ((1 + s) / 2) * ((1 + s) / 2) =
      (k : ℚ) • (1 : K) + (1 : ℚ) • ((1 + s) / 2) := by
    simp only [Algebra.smul_def, map_one, one_mul, map_intCast]
    have hsk : s ^ 2 = 1 + 4 * (k : K) := by rw [hs, hk]; push_cast; rfl
    linear_combination hsk / 4
  have hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr k 1) := by
    simp only [QuadraticAlgebra.discr_def, one_pow]
    rw [add_comm]
    apply Int.isFundamentalDiscr_four_mul_add_one.mpr
    simpa [hk, add_comm] using hsq
  exact integral_equivalence k 1 hfund (by simpa using hdisc) K hK ((1 + s) / 2)
    (by simpa using hroot)

private theorem primitive_of_prime_power (d x y : ℤ) (p l : ℕ) (hp : p.Prime)
    (hnorm : |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l) (hpd : ¬ (p : ℤ) ∣ d)
    (hxy : ¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y) : IsCoprime x (d * y) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  apply Nat.coprime_of_dvd
  intro q hq hqx hqdy
  rw [← Int.natCast_dvd] at hqx hqdy
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hn : (q : ℤ) ∣ x ^ 2 - d * y ^ 2 :=
    (dvd_pow hqx two_ne_zero).sub (by simpa [pow_two, mul_assoc] using hqdy.mul_right y)
  have hqp : (q : ℤ) ∣ (p : ℤ) := hqZ.dvd_of_dvd_pow (by rwa [← hnorm, dvd_abs])
  have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (Int.natCast_dvd_natCast.mp hqp)
  subst q
  have hpy : (p : ℤ) ∣ y := (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hqdy |>.resolve_left hpd
  rcases hxy with hx | hy
  · exact hx hqx
  · exact hy hpy

private theorem cube_im_even (k : ℤ) (hk : k % 2 = 1) (z : QuadraticAlgebra ℤ k 1) :
    Even (z ^ 3).im := by
  have hi : (z ^ 3).im = z.im * (3 * z.re ^ 2 + 3 * z.re * z.im + (k + 1) * z.im ^ 2) := by
    simp [pow_succ, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
    ring
  apply even_iff_two_dvd.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [hi]
  have hk2 : (k : ZMod 2) = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mpr (by omega)
    exact sub_eq_zero.mp (by simpa using h)
  have hm : ∀ a b : ZMod 2, b * (3 * a ^ 2 + 3 * a * b + (1 + 1) * b ^ 2) = 0 := by decide
  push_cast
  rw [hk2]
  exact hm _ _

private theorem two_mem (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h5 : d % 8 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    2 ∈ strictPrimitivePrimes d := by
  let k := (d - 1) / 4
  have hk : d = 1 + 4 * k := by dsimp [k]; omega
  obtain ⟨e, he⟩ := half_integral_coordinates d k hd hsq hk K hK s hs
  obtain ⟨u, hu⟩ := hη
  let z := e.symm (u : NumberField.RingOfIntegers K)
  have hz : ((u : NumberField.RingOfIntegers K) : K) =
      (z.re : K) + (z.im : K) * ((1 + s) / 2) := by
    simpa [z] using he z
  have hb : ¬ Even z.im := by
    rintro ⟨b, hb⟩
    apply hu
    have hform : ((u : NumberField.RingOfIntegers K) : K) =
        ((z.re + b : ℤ) : K) + (b : K) * s := by
      rw [hz, hb]
      push_cast
      ring
    rw [hform]
    exact (Algebra.adjoin ℤ {s}).add_mem
      ((Algebra.adjoin ℤ {s}).algebraMap_mem (z.re + b))
      ((Algebra.adjoin ℤ {s}).mul_mem
        ((Algebra.adjoin ℤ {s}).algebraMap_mem b) (Algebra.subset_adjoin (by simp)))
  have hn : |QuadraticAlgebra.norm z| = 1 := by
    have hunit : IsUnit z := u.isUnit.map e.symm.toRingHom
    rcases Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hunit) with h | h
    · simp [h]
    · simp [h]
  have hnorm : |(2 * z.re + z.im) ^ 2 - d * z.im ^ 2| = (2 : ℤ) ^ 2 := by
    have hf : 4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 - d * z.im ^ 2 := by
      simpa [QuadraticAlgebra.trace_def, QuadraticAlgebra.discr_def, hk] using
        QuadraticAlgebra.four_mul_norm_eq z
    rw [← hf, abs_mul, hn]
    norm_num
  have hpd : ¬ (2 : ℤ) ∣ d := by
    intro h
    have := Int.emod_eq_zero_of_dvd h
    omega
  have hx : ¬ (2 : ℤ) ∣ 2 * z.re + z.im := by
    intro h
    apply hb
    apply even_iff_two_dvd.mpr
    have hsub := h.sub (dvd_mul_right 2 z.re)
    simpa using hsub
  exact ⟨Nat.prime_two, 2, by norm_num, 2 * z.re + z.im, z.im,
    primitive_of_prime_power d _ _ 2 2 Nat.prime_two hnorm hpd (Or.inl hx), hnorm⟩

open UniqueFactorizationMonoid in
private theorem split_ideals (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K)).ncard = 2) :
    ∃ P Q : Ideal (integralClosure ℤ K), P ≠ Q ∧
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) ∧
      Q ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) ∧
      Ideal.absNorm P = p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (integralClosure ℤ K)) =
      Ideal.span {(p : integralClosure ℤ K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hmem : ∀ P : Ideal (integralClosure ℤ K),
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) ↔
        P ∈ normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) := by
    intro P
    rw [Ideal.mem_primesOver_iff_mem_normalizedFactors _ hne, hmap]
  rcases NumberField.normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, hP, _⟩ | ⟨P, hF, _⟩ | ⟨P, hF, _⟩
  · exact ⟨P, Q, hPQ, (hmem P).mpr (by simp [hF]), (hmem Q).mpr (by simp [hF]), hP⟩
  · have hset : (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) = {P} := by
      ext Q
      simp [hmem, hF]
    simp [hset] at hsplit
  · have hset : (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) = {P} := by
      ext Q
      simp [hmem, hF]
    simp [hset] at hsplit

open scoped nonZeroDivisors in
/- A split prime `p` has a prime `P` above it with a principal power `P ^ n = (β)`; no power of
`β` is divisible by `p`, since `β` lies outside the other prime `Q` above `p`. -/
private theorem exists_generator (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    ∃ (β : NumberField.RingOfIntegers K) (n : ℕ), 0 < n ∧
      (Algebra.norm ℤ β).natAbs = p ^ n ∧
      ∀ m : ℕ, ¬ (p : NumberField.RingOfIntegers K) ∣ β ^ (m + 1) := by
  classical
  have hI : ∃ P Q : Ideal (NumberField.RingOfIntegers K), P ≠ Q ∧
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K) ∧
      Q ∈ (Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K) ∧
      Ideal.absNorm P = p := split_ideals K hK p hp hsplit
  obtain ⟨P, Q, hPQ, hP, hQ, hNP⟩ := hI
  let : Fact p.Prime := ⟨hp⟩
  let : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : Q.IsPrime := hQ.1
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  have hPmax : P.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP
  have hP0 : P ≠ 0 := by
    intro h
    have hnorm := hNP
    simp only [h, map_zero] at hnorm
    exact hp.ne_zero hnorm.symm
  let J : (Ideal (NumberField.RingOfIntegers K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hP0⟩
  let n := orderOf (ClassGroup.mk0 J)
  have hn : 0 < n := orderOf_pos _
  have hprincipal : (P ^ n).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem J.2 n)).mp
    change ClassGroup.mk0 (J ^ n) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  let := hprincipal
  obtain ⟨β, hβ⟩ := Submodule.IsPrincipal.principal (P ^ n)
  have hβ' : P ^ n = Ideal.span {β} := hβ
  have hnormβ : (Algebra.norm ℤ β).natAbs = p ^ n := by
    rw [← Ideal.absNorm_span_singleton, ← hβ', map_pow, hNP]
  refine ⟨β, n, hn, hnormβ, fun m hdiv => ?_⟩
  have hpQ : (p : NumberField.RingOfIntegers K) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (by simp))
  have hβQ : β ∈ Q := hQ.1.mem_of_pow_mem (m + 1)
    (by obtain ⟨v, hv⟩ := hdiv; rw [hv]; exact Q.mul_mem_right v hpQ)
  have hle : P ^ n ≤ Q := by
    rw [hβ']
    exact Ideal.span_le.mpr (by simpa using hβQ)
  exact hPQ (hPmax.eq_of_le hQ.1.ne_top (Ideal.IsPrime.le_of_pow_le hle))

/- A prime that splits and is covered by Theorem 7 does not divide `d`. -/
private theorem not_dvd_of_split (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2 ∨ d % 8 = 1 ∨ d % 4 = 2)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    ¬ (p : ℤ) ∣ d := by
  obtain ⟨x₀, y₀, hcop₀, hdiv₀⟩ :=
    (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp h2).mpr hsplit
  intro h
  have hx : (p : ℤ) ∣ x₀ ^ 2 := by
    have hsum := hdiv₀.add (h.mul_right (y₀ ^ 2))
    simpa using hsum
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
    (hcop₀.isUnit_of_dvd' ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hx) (h.mul_right y₀))

private theorem odd_split_mem (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h5 : d % 8 = 5) (p : ℕ) (hp : p.Prime) (hpd : ¬ (p : ℤ) ∣ d)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    p ∈ strictPrimitivePrimes d := by
  classical
  let k := (d - 1) / 4
  have hk : d = 1 + 4 * k := by dsimp [k]; omega
  have hk2 : k % 2 = 1 := by dsimp [k]; omega
  obtain ⟨e, he⟩ := half_integral_coordinates d k hd hsq hk K hK s hs
  obtain ⟨β, n, hn, hnormβ, hndiv⟩ := exists_generator K hK p hp hsplit
  let z := e.symm β
  let w := z ^ 3
  obtain ⟨y, hy⟩ := cube_im_even k hk2 z
  have hy' : w.im = y + y := hy
  have hnz : |QuadraticAlgebra.norm z| = (p : ℤ) ^ n := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hnormβ
    rw [Int.natCast_natAbs, Nat.cast_pow] at h
    rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e]
    simpa [z] using h
  have hnw : |QuadraticAlgebra.norm w| = (p : ℤ) ^ (n * 3) := by
    dsimp [w]
    rw [map_pow, abs_pow, hnz, ← pow_mul]
  have hnorm : |(w.re + y) ^ 2 - d * y ^ 2| = (p : ℤ) ^ (n * 3) := by
    have hf := QuadraticAlgebra.four_mul_norm_eq w
    simp only [QuadraticAlgebra.trace_def, QuadraticAlgebra.discr_def, one_pow, one_mul] at hf
    rw [hy'] at hf
    have hEq : (w.re + y) ^ 2 - d * y ^ 2 = QuadraticAlgebra.norm w := by
      rw [hk]
      nlinarith only [hf]
    rw [hEq, hnw]
  have hxy : ¬ (p : ℤ) ∣ w.re + y ∨ ¬ (p : ℤ) ∣ y := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb⟩ := h.2
    have hwdiv : (p : QuadraticAlgebra ℤ k 1) ∣ w := by
      refine ⟨⟨a - b, 2 * b⟩, ?_⟩
      ext <;> simp
      · linear_combination ha - hb
      · linear_combination hy' + 2 * hb
    apply hndiv 2
    obtain ⟨v, hv⟩ := hwdiv
    refine ⟨e v, ?_⟩
    have h := congrArg e hv
    simpa [w, z] using h
  exact ⟨hp, n * 3, by omega, w.re + y, y,
    primitive_of_prime_power d _ _ p (n * 3) hp hnorm hpd hxy, hnorm⟩

/- The elements of `ℤ[s]` are the `a + b s` with integers `a` and `b`. -/
private theorem exists_eq_of_mem_adjoin {K : Type*} [Field K] (d : ℤ) (s : K) (hs : s ^ 2 = d)
    {w : K} (hw : w ∈ Algebra.adjoin ℤ {s}) : ∃ a b : ℤ, w = a + b * s := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by simp [hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a * a' + b * b' * d, a * b' + a' * b, by push_cast; linear_combination (b * b' : K) * hs⟩

/- A square root of a square-free integer `d > 1` is not rational. -/
private theorem not_exists_rat_eq (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    {K : Type*} [Field K] [CharZero K] (s : K) (hs : s ^ 2 = d) :
    ¬ ∃ q : ℚ, (q : K) = s := by
  rintro ⟨q, rfl⟩
  have hq : q ^ 2 = d := by exact_mod_cast hs
  have hdsq : IsSquare (d : ℚ) := ⟨q, by rw [← hq, sq]⟩
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hdsq
  have hu : IsUnit z := hsq z ⟨1, by simp [hz]⟩
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [h] at hz <;> omega

/- For `d ≡ 5 (mod 8)` with every unit in `ℤ[s]`, `2` is not strictly primitive: a solution would
have `x` and `y` odd and `x ^ 2 - d y ^ 2 = ± 4`, so `(x + y s) / 2` would be a unit outside
`ℤ[s]`. -/
private theorem two_not_mem (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h5 : d % 8 = 5)
    (hU : ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∈ Algebra.adjoin ℤ {s}) :
    2 ∉ strictPrimitivePrimes d := by
  rintro ⟨-, l, hl, x, y, hxy, hnorm⟩
  have hdvd : (2 : ℤ) ∣ x ^ 2 - d * y ^ 2 := by
    rw [← dvd_abs, hnorm]
    exact dvd_pow_self _ hl.ne'
  have hx2 : x ^ 2 % 2 = x % 2 := Int.sq_emod_two x
  have hy2 : y ^ 2 % 2 = y % 2 := Int.sq_emod_two y
  have hpar : x % 2 = y % 2 := by
    have h1 : (x ^ 2 - d * y ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd
    have h2 : (d * y ^ 2) % 2 = y ^ 2 % 2 := by
      rw [Int.mul_emod]
      have : d % 2 = 1 := by omega
      rw [this, one_mul, Int.emod_emod_of_dvd _ (by norm_num)]
    omega
  have hxodd : Odd x := by
    rw [Int.odd_iff]
    by_contra hx
    have hx0 : (2 : ℤ) ∣ x := by omega
    have hy0 : (2 : ℤ) ∣ d * y := (show (2 : ℤ) ∣ y by omega).mul_left d
    exact absurd (hxy.isUnit_of_dvd' hx0 hy0) (by decide)
  have hyodd : Odd y := Int.odd_iff.mpr (by have := Int.odd_iff.mp hxodd; omega)
  have hx8 := Int.eight_dvd_sq_sub_one_of_odd hxodd
  have hy8 : (8 : ℤ) ∣ d * y ^ 2 - d := by
    have := (Int.eight_dvd_sq_sub_one_of_odd hyodd).mul_left d
    rwa [mul_sub, mul_one] at this
  have hmod : (x ^ 2 - d * y ^ 2) % 8 = 4 := by omega
  have hl2 : l = 2 := by
    rcases abs_eq (by positivity : (0 : ℤ) ≤ 2 ^ l) |>.mp hnorm with h | h <;>
      rw [h] at hmod <;>
      rcases l with _ | _ | _ | l
    all_goals omega
  subst hl2
  let k := (d - 1) / 4
  have hk : d = 1 + 4 * k := by dsimp [k]; omega
  obtain ⟨e, he⟩ := half_integral_coordinates d k hd hsq hk K hK s hs
  obtain ⟨m, hm⟩ : ∃ m, x - y = 2 * m := ⟨(x - y) / 2, by omega⟩
  let z : QuadraticAlgebra ℤ k 1 := ⟨m, y⟩
  have hnz : 4 * QuadraticAlgebra.norm z = x ^ 2 - d * y ^ 2 := by
    rw [QuadraticAlgebra.four_mul_norm_eq]
    simp only [z, QuadraticAlgebra.trace_def, QuadraticAlgebra.discr_def, one_pow, one_mul]
    rw [hk, show x = 2 * m + y by omega]
  have hunit : IsUnit z := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [Int.isUnit_iff]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2 ^ 2) |>.mp hnorm with h | h <;> omega
  obtain ⟨a, b, hab⟩ := exists_eq_of_mem_adjoin d s hs (hU ((hunit.map e).unit))
  have hval : ((x : K) + (y : K) * s) / 2 = a + b * s := by
    rw [← hab]
    change _ = ((e z : NumberField.RingOfIntegers K) : K)
    rw [he z]
    simp only [z]
    rw [show (x : K) = 2 * m + y by exact_mod_cast (show x = 2 * m + y by omega)]
    ring
  have hyb : (y : K) - 2 * b ≠ 0 := by
    have : y - 2 * b ≠ 0 := by have := Int.odd_iff.mp hyodd; omega
    exact_mod_cast this
  apply not_exists_rat_eq d hd hsq s hs
  refine ⟨(2 * a - x) / (y - 2 * b), ?_⟩
  push_cast
  field_simp
  linear_combination (-2 : K) * hval

/- For `d ≡ 1 (mod 8)`, every split prime `p ∤ d` is strictly primitive. A generator `β` of a
principal power of a prime above `p` has odd norm unless `p = 2`; in the first case `β` lies in
`ℤ[s]`, and in the second `2 β` does, with an odd rational coordinate. -/
private theorem split_mem_of_one (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h1 : d % 8 = 1) (p : ℕ) (hp : p.Prime) (hpd : ¬ (p : ℤ) ∣ d)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    p ∈ strictPrimitivePrimes d := by
  classical
  let k := (d - 1) / 4
  have hk : d = 1 + 4 * k := by dsimp [k]; omega
  have hk2 : k % 2 = 0 := by dsimp [k]; omega
  obtain ⟨e, he⟩ := half_integral_coordinates d k hd hsq hk K hK s hs
  obtain ⟨β, n, hn, hnormβ, hndiv⟩ := exists_generator K hK p hp hsplit
  let z := e.symm β
  have hnz : |QuadraticAlgebra.norm z| = (p : ℤ) ^ n := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hnormβ
    rw [Int.natCast_natAbs, Nat.cast_pow] at h
    rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e]
    simpa [z] using h
  have h4 : 4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 - d * z.im ^ 2 := by
    rw [QuadraticAlgebra.four_mul_norm_eq]
    simp only [QuadraticAlgebra.trace_def, QuadraticAlgebra.discr_def, one_pow, one_mul]
    rw [hk]
  rcases Int.emod_two_eq_zero_or_one z.im with him | him
  · obtain ⟨b, hb⟩ : ∃ b, z.im = 2 * b := ⟨z.im / 2, by omega⟩
    have hnorm : |(z.re + b) ^ 2 - d * b ^ 2| = (p : ℤ) ^ n := by
      have hEq : (z.re + b) ^ 2 - d * b ^ 2 = QuadraticAlgebra.norm z := by
        rw [hb] at h4
        have h4' : 4 * ((z.re + b) ^ 2 - d * b ^ 2) = 4 * QuadraticAlgebra.norm z := by
          linear_combination (-1 : ℤ) * h4
        exact mul_left_cancel₀ (by norm_num) h4'
      rw [hEq, hnz]
    have hxy : ¬ (p : ℤ) ∣ z.re + b ∨ ¬ (p : ℤ) ∣ b := by
      by_contra h
      push Not at h
      obtain ⟨u, hu⟩ := h.1
      obtain ⟨v, hv⟩ := h.2
      have hzdiv : (p : QuadraticAlgebra ℤ k 1) ∣ z := by
        refine ⟨⟨u - v, 2 * v⟩, ?_⟩
        ext <;> simp
        · linear_combination hu - hv
        · linear_combination hb + 2 * hv
      apply hndiv 0
      obtain ⟨w, hw⟩ := hzdiv
      refine ⟨e w, ?_⟩
      have h := congrArg e hw
      simpa [z] using h
    exact ⟨hp, n, hn, z.re + b, b, primitive_of_prime_power d _ _ p n hp hnorm hpd hxy, hnorm⟩
  · have heven : (2 : ℤ) ∣ QuadraticAlgebra.norm z := by
      rw [QuadraticAlgebra.norm_def]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      have hk' : (k : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr (by omega)
      have hi' : (z.im : ZMod 2) = 1 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.im - 1) 2).mpr (by omega)
        exact sub_eq_zero.mp (by simpa using h)
      have hm : ∀ r : ZMod 2, r * r + 1 * r * 1 - 0 * 1 * 1 = 0 := by decide
      push_cast
      rw [hk', hi']
      exact hm _
    have hp2 : p = 2 := by
      have h2p : (2 : ℤ) ∣ (p : ℤ) ^ n := by rw [← hnz, dvd_abs]; exact heven
      have h2 : (2 : ℤ) ∣ (p : ℤ) := Int.prime_two.dvd_of_dvd_pow h2p
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Int.natCast_dvd_natCast.mp h2)).symm
    subst hp2
    have hnorm : |(2 * z.re + z.im) ^ 2 - d * z.im ^ 2| = ((2 : ℕ) : ℤ) ^ (n + 2) := by
      rw [← h4, abs_mul, hnz, pow_add]
      norm_num
      ring
    have hx : ¬ ((2 : ℕ) : ℤ) ∣ 2 * z.re + z.im := by
      intro h
      have := Int.emod_eq_zero_of_dvd h
      push_cast at this
      omega
    exact ⟨hp, n + 2, by omega, 2 * z.re + z.im, z.im,
      primitive_of_prime_power d _ _ 2 (n + 2) hp hnorm hpd (Or.inl hx), hnorm⟩

/- For `d ≡ 2 (mod 4)` the ring of integers is `ℤ[s]`, so a generator of a principal power of a
prime above a split prime `p ∤ d` gives a strictly primitive solution directly. -/
private theorem split_mem_of_two_mod_four (d : ℤ) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h2 : d % 4 = 2) (p : ℕ) (hp : p.Prime) (hpd : ¬ (p : ℤ) ∣ d)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    p ∈ strictPrimitivePrimes d := by
  classical
  have hdisc : ¬ IsSquare (QuadraticAlgebra.discr (d : ℚ) (0 : ℚ)) := by
    intro h
    have hdsq : IsSquare (d : ℚ) := by
      obtain ⟨r, hr⟩ := h
      refine ⟨r / 2, ?_⟩
      simp only [QuadraticAlgebra.discr_def] at hr
      linear_combination hr / 4
    obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hdsq
    have hu : IsUnit z := hsq z ⟨1, by simp [hz]⟩
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h] at hz <;> omega
  have hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr d 0) := by
    simp only [QuadraticAlgebra.discr_def]
    rw [show (0 : ℤ) ^ 2 + 4 * d = 4 * d by ring]
    exact Int.isFundamentalDiscr_four_mul.mpr ⟨hsq, Or.inl h2⟩
  have hroot : s * s = (d : ℚ) • (1 : K) + (0 : ℚ) • s := by
    rw [← sq, hs]
    simp [Algebra.smul_def]
  obtain ⟨e, he⟩ := integral_equivalence d 0 hfund (by simpa using hdisc) K hK s
    (by simpa using hroot)
  obtain ⟨β, n, hn, hnormβ, hndiv⟩ := exists_generator K hK p hp hsplit
  let z := e.symm β
  have hnz : |QuadraticAlgebra.norm z| = (p : ℤ) ^ n := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hnormβ
    rw [Int.natCast_natAbs, Nat.cast_pow] at h
    rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e]
    simpa [z] using h
  have hnorm : |z.re ^ 2 - d * z.im ^ 2| = (p : ℤ) ^ n := by
    rw [← hnz, QuadraticAlgebra.norm_def]
    ring_nf
  have hxy : ¬ (p : ℤ) ∣ z.re ∨ ¬ (p : ℤ) ∣ z.im := by
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ := h.1
    obtain ⟨v, hv⟩ := h.2
    have hzdiv : (p : QuadraticAlgebra ℤ d 0) ∣ z := by
      refine ⟨⟨u, v⟩, ?_⟩
      ext <;> simp [hu, hv]
    apply hndiv 0
    obtain ⟨w, hw⟩ := hzdiv
    refine ⟨e w, ?_⟩
    have h := congrArg e hw
    simpa [z] using h
  exact ⟨hp, n, hn, z.re, z.im, primitive_of_prime_power d _ _ p n hp hnorm hpd hxy, hnorm⟩

/-- **Strictly primitive primes are 2 and the split primes.** Let $d > 1$ be a square-free
integer, let $K$ be any number field of degree $2$ over $\mathbb{Q}$ containing an element $s$
with $s^2 = d$, and let $\mathcal{O}_K$ be its ring of integers. Suppose that $d \equiv 5 \pmod 8$
and that some unit of $\mathcal{O}_K$ does not lie in $\mathbb{Z}[s]$ (equivalently, the
fundamental unit of $K$ does not lie in $\mathbb{Z}[s]$). Then $S(d)$, the set of primes $p$ for
which $|x^2 - d y^2| = p^l$ has an integral solution with $x$ and $d y$ coprime for some integer
$l > 0$, consists of $2$ together with the primes $p$ that split in $K$, that is, for which
exactly two prime ideals of $\mathcal{O}_K$ lie over $p\mathbb{Z}$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(b)
(`integers-2024-A111-thm-8`). -/
public theorem strictPrimitivePrimes_eq_split_insert_two (d : ℤ) (hd : 1 < d)
    (hsq : Squarefree d) (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h5 : d % 8 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    strictPrimitivePrimes d = insert 2
      {p : ℕ | p.Prime ∧
        ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2}
    := by
  classical
  ext p
  constructor
  · intro hp
    by_cases hp2 : p = 2
    · exact Set.mem_insert_iff.mpr (Or.inl hp2)
    · refine Set.mem_insert_iff.mpr (Or.inr ⟨hp.1, ?_⟩)
      obtain ⟨l, hl, x, y, hxy, hnorm⟩ := hp.2
      apply (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp.1 (Or.inl hp2)).mp
      refine ⟨x, y, hxy, (dvd_abs _ _).mp ?_⟩
      rw [hnorm]
      exact dvd_pow_self _ hl.ne'
  · intro hp
    rcases Set.mem_insert_iff.mp hp with hp | hp
    · subst p
      exact two_mem d hd hsq K hK s hs h5 hη
    · by_cases hp2 : p = 2
      · subst p
        exact two_mem d hd hsq K hK s hs h5 hη
      · exact odd_split_mem d hd hsq K hK s hs h5 p hp.1
          (not_dvd_of_split d hd hsq K hK s hs p hp.1 (Or.inl hp2) hp.2) hp.2


/-- **Strictly primitive primes are the split primes.** Let $d > 1$ be a square-free integer, let
$K$ be any number field of degree $2$ over $\mathbb{Q}$ containing an element $s$ with $s^2 = d$,
and let $\mathcal{O}_K$ be its ring of integers. Suppose that $d \equiv 1 \pmod 8$, or that
$d \equiv 5 \pmod 8$ and every unit of $\mathcal{O}_K$ lies in $\mathbb{Z}[s]$, or that
$d \equiv 2 \pmod 4$. Then $S(d)$, the set of primes $p$ for which $|x^2 - d y^2| = p^l$ has an
integral solution with $x$ and $d y$ coprime for some integer $l > 0$, is the set of primes $p$
that split in $K$, that is, for which exactly two prime ideals of $\mathcal{O}_K$ lie over
$p\mathbb{Z}$.

Every unit of $\mathcal{O}_K$ lies in $\mathbb{Z}[s]$ exactly when the fundamental unit $\eta$ of
$K$ does, since the units are $\pm \eta^n$. The source also lists $d \equiv 3 \pmod 4$, where the
statement fails: $2 \in S(3)$ because $|1^2 - 3 \cdot 1^2| = 2$, but $2$ ramifies in
$\mathbb{Q}(\sqrt{3})$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(a)
(`integers-2024-A111-thm-8`). -/
public theorem strictPrimitivePrimes_eq_split (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = d)
    (hcase : d % 8 = 1 ∨ (d % 8 = 5 ∧ ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∈ Algebra.adjoin ℤ {s}) ∨ d % 4 = 2) :
    strictPrimitivePrimes d =
      {p : ℕ | p.Prime ∧
        ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2} := by
  classical
  ext p
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    have h2 : p ≠ 2 ∨ d % 8 = 1 ∨ d % 4 = 2 := by
      rcases hcase with h | ⟨h5, hU⟩ | h
      · exact Or.inr (Or.inl h)
      · left
        rintro rfl
        exact two_not_mem d hd hsq K hK s hs h5 hU hp
      · exact Or.inr (Or.inr h)
    obtain ⟨l, hl, x, y, hxy, hnorm⟩ := hp.2
    apply (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp.1 h2).mp
    refine ⟨x, y, hxy, (dvd_abs _ _).mp ?_⟩
    rw [hnorm]
    exact dvd_pow_self _ hl.ne'
  · rintro ⟨hp, hsplit⟩
    rcases hcase with h1 | ⟨h5, -⟩ | h2
    · exact split_mem_of_one d hd hsq K hK s hs h1 p hp
        (not_dvd_of_split d hd hsq K hK s hs p hp (Or.inr (Or.inl h1)) hsplit) hsplit
    · have hpd : ¬ (p : ℤ) ∣ d := by
        by_cases hp2 : p = 2
        · subst hp2
          intro h
          have := Int.emod_eq_zero_of_dvd h
          omega
        · exact not_dvd_of_split d hd hsq K hK s hs p hp (Or.inl hp2) hsplit
      exact odd_split_mem d hd hsq K hK s hs h5 p hp hpd hsplit
    · exact split_mem_of_two_mod_four d hsq K hK s hs h2 p hp
        (not_dvd_of_split d hd hsq K hK s hs p hp (Or.inr (Or.inr h2)) hsplit) hsplit

end

end MetaMathlibExt
