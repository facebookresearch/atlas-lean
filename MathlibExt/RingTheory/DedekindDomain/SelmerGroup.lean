/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic

/-!
# Finiteness of Selmer groups over number fields

Generic Dedekind-domain Selmer finiteness machinery: order-of-vanishing
counts at height-one primes, root ideals and class-group bounds, and the
resulting finiteness of `IsDedekindDomain.selmerGroup S n` for finite
`S` over a number field (`finite_selmerGroup`). Moved here from
`MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeil`, which imports
this module, so the broadly reusable Selmer API is available without
the elliptic-curve development.
-/

@[expose] public section

namespace MathlibExt.RingTheory.DedekindDomain.SelmerGroup

open scoped nonZeroDivisors NumberField

theorem mwFiniteQuotientPow (A : Type*) [CommGroup A] [Group.FG A]
    {n : ℕ} (hn : n ≠ 0) :
    Finite (A ⧸ (powMonoidHom n : A →* A).range) := by
  let _ := Subgroup.finiteIndex_range_powMonoidHom_of_fg A hn
  exact Subgroup.finite_quotient_of_finiteIndex

/-- The order of `a` at the height-one prime `v`, defined as
`-Multiplicative.toAdd (v.valuationOfNeZero a)`. -/
noncomputable def mwOrderAt {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) : ℤ :=
  -Multiplicative.toAdd (v.valuationOfNeZero a)

theorem mwOrderAt_eq_count {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    mwOrderAt v a = FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰ (a : K)) := by
  let r := (IsLocalization.sec R⁰ (a : K)).1
  let d := (IsLocalization.sec R⁰ (a : K)).2
  have hd : algebraMap R K (d : R) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) d.property
  have hspan : FractionalIdeal.spanSingleton R⁰ (a : K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K (d : R))⁻¹ *
        (Ideal.span {r} : Ideal R) := by
    rw [FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul (FractionalIdeal.spanSingleton R⁰)]
    apply congr_arg
    rw [← IsLocalization.sec_spec R⁰ (a : K)]
    simp only [d]
    field_simp
  rw [FractionalIdeal.count_well_defined K v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr a.ne_zero) hspan]
  change -(-((Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {r} : Ideal R)).factors : ℤ) -
      -((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {(d : R)} : Ideal R)).factors : ℤ)) = _
  ring

theorem mwOrderAt_dvd {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {n : ℕ}
    (x : @IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n)
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    (n : ℤ) ∣ mwOrderAt v (Quotient.out x.1) := by
  have hx := x.2 v (Set.notMem_empty v)
  have hx' : v.valuationOfNeZeroMod n
      ((QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)
        (Quotient.out x.1)) = 1 := by
    have hout :
        (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)
            (Quotient.out x.1) = x.1 :=
      Quotient.out_eq x.1
    rw [hout]
    exact hx
  have hval : v.valuationOfNeZeroMod n
      ((QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)
        (Quotient.out x.1)) =
        Multiplicative.ofAdd
          ((-mwOrderAt v (Quotient.out x.1) : ℤ) : ZMod n) := by
    erw [IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod,
      MonoidHom.comp_apply, QuotientGroup.map_mk']
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd
        (v.valuationOfNeZero (Quotient.out x.1)) : ℤ) : ZMod n) = _
    simp only [mwOrderAt, neg_neg]
  rw [hval] at hx'
  change ((-mwOrderAt v (Quotient.out x.1) : ℤ) : ZMod n) = 0 at hx'
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx'
  exact dvd_neg.mp hdiv

theorem mwOrderAt_eventuallyEq_zero {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a : Kˣ) :
    ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum R in Filter.cofinite,
      mwOrderAt v a = 0 := by
  simpa only [mwOrderAt_eq_count] using
    FractionalIdeal.finite_factors
      (FractionalIdeal.spanSingleton R⁰ (a : K))

theorem mwOrderAt_mul {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    mwOrderAt v (a * b) = mwOrderAt v a + mwOrderAt v b := by
  simp only [mwOrderAt, map_mul]
  rw [toAdd_mul]
  ring

theorem mwOrderAt_pow {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) (m : ℕ) :
    mwOrderAt v (a ^ m) = (m : ℤ) * mwOrderAt v a := by
  induction m with
  | zero =>
      simp only [pow_zero, mwOrderAt, map_one, toAdd_one, neg_zero,
        Nat.cast_zero, zero_mul]
  | succ m hm =>
      rw [pow_succ, mwOrderAt_mul, hm, Nat.cast_add, Nat.cast_one]
      ring

/-- The fractional ideal `∏ᶠ v, v ^ (mwOrderAt v a / n)`, dividing each `v`-adic order
of `a` by `n`. -/
noncomputable def mwRootIdeal {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (a : Kˣ) : FractionalIdeal R⁰ K :=
  ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R,
    (v.asIdeal : FractionalIdeal R⁰ K) ^ (mwOrderAt v a / (n : ℤ))

theorem mwRootIdeal_ne_zero {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (a : Kˣ) :
    (mwRootIdeal (R := R) n a : FractionalIdeal R⁰ K) ≠ 0 := by
  apply finprod_ne_zero
  intro v
  exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

theorem mwRootIdeal_one {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) : mwRootIdeal (R := R) (K := K) n 1 = 1 := by
  simp only [mwRootIdeal, mwOrderAt, map_one, toAdd_one, neg_zero,
    Int.zero_ediv, zpow_zero]
  exact finprod_one

theorem mwCount_rootIdeal {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (a : Kˣ) (v : IsDedekindDomain.HeightOneSpectrum R) :
    FractionalIdeal.count K v (mwRootIdeal (R := R) n a) =
      mwOrderAt v a / (n : ℤ) := by
  apply FractionalIdeal.count_finprod
  filter_upwards [mwOrderAt_eventuallyEq_zero a] with w hw
  simp only [hw, Int.zero_ediv]

theorem mwFractionalIdeal_ext_count {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      FractionalIdeal.count K v I = FractionalIdeal.count K v J) :
    I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  apply finprod_congr
  intro v
  rw [h v]

theorem mwRootIdeal_pow {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (a : Kˣ)
    (hdiv : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      (n : ℤ) ∣ mwOrderAt v a) :
    mwRootIdeal (R := R) n a ^ n =
      FractionalIdeal.spanSingleton R⁰ (a : K) := by
  apply mwFractionalIdeal_ext_count
  · exact pow_ne_zero _ (mwRootIdeal_ne_zero (R := R) n a)
  · exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr a.ne_zero
  intro v
  rw [FractionalIdeal.count_pow, mwCount_rootIdeal, ← mwOrderAt_eq_count]
  rw [mul_comm, Int.ediv_mul_cancel (hdiv v)]

theorem mwRootIdeal_mul_pow {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (hn : n ≠ 0) (a b c z : Kˣ) (hc : c = a * b * z ^ n)
    (ha : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      (n : ℤ) ∣ mwOrderAt v a)
    (hb : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      (n : ℤ) ∣ mwOrderAt v b) :
    mwRootIdeal (R := R) n c = mwRootIdeal n a * mwRootIdeal n b *
      FractionalIdeal.spanSingleton R⁰ (z : K) := by
  apply mwFractionalIdeal_ext_count
  · exact mwRootIdeal_ne_zero (R := R) n c
  · exact mul_ne_zero
      (mul_ne_zero (mwRootIdeal_ne_zero (R := R) n a)
        (mwRootIdeal_ne_zero (R := R) n b))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr z.ne_zero)
  intro v
  rw [mwCount_rootIdeal, FractionalIdeal.count_mul K v
      (mul_ne_zero (mwRootIdeal_ne_zero (R := R) n a)
        (mwRootIdeal_ne_zero (R := R) n b))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr z.ne_zero),
    FractionalIdeal.count_mul K v (mwRootIdeal_ne_zero (R := R) n a)
      (mwRootIdeal_ne_zero (R := R) n b), mwCount_rootIdeal,
    mwCount_rootIdeal, ← mwOrderAt_eq_count]
  rcases ha v with ⟨qa, hqa⟩
  rcases hb v with ⟨qb, hqb⟩
  rw [hc, mwOrderAt_mul, mwOrderAt_mul, mwOrderAt_pow, hqa, hqb]
  have hn' : (n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hn
  rw [Int.mul_ediv_cancel_left qa hn', Int.mul_ediv_cancel_left qb hn']
  rw [show (n : ℤ) * qa + (n : ℤ) * qb + (n : ℤ) * mwOrderAt v z =
      (n : ℤ) * (qa + qb + mwOrderAt v z) by ring]
  rw [Int.mul_ediv_cancel_left _ hn']

theorem mwQuotientOut_mul {K : Type*} [Field K] {n : ℕ}
    (x y : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    ∃ z : Kˣ, Quotient.out (x * y) =
      Quotient.out x * Quotient.out y * z ^ n := by
  let q := QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range
  have hx : q (Quotient.out x) = x := Quotient.out_eq x
  have hy : q (Quotient.out y) = y := Quotient.out_eq y
  have hxy : q (Quotient.out (x * y)) = x * y := Quotient.out_eq (x * y)
  have heq : q (Quotient.out (x * y)) =
      q (Quotient.out x * Quotient.out y) := by
    rw [hxy, map_mul, hx, hy]
  rcases (QuotientGroup.eq_iff_div_mem.mp heq) with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  change z ^ n = _ at hz
  calc
    Quotient.out (x * y) =
        Quotient.out (x * y) / (Quotient.out x * Quotient.out y) *
          (Quotient.out x * Quotient.out y) := by
      exact (div_mul_cancel _ _).symm
    _ = z ^ n * (Quotient.out x * Quotient.out y) := by rw [← hz]
    _ = Quotient.out x * Quotient.out y * z ^ n := by ac_rfl

/-- `mwRootIdeal n a` as a unit of the fractional ideals (it is nonzero). -/
noncomputable def mwRootIdealUnit {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (a : Kˣ) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (mwRootIdeal (R := R) n a) (mwRootIdeal_ne_zero (R := R) n a)

theorem mwClassGroup_mk_spanSingleton {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (z : Kˣ) :
    ClassGroup.mk K
        (Units.mk0 (FractionalIdeal.spanSingleton R⁰ (z : K))
          (FractionalIdeal.spanSingleton_ne_zero_iff.mpr z.ne_zero)) = 1 := by
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff]
  exact ⟨z, rfl⟩

theorem mwRootClass_mul_pow {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (hn : n ≠ 0) (a b c z : Kˣ) (hc : c = a * b * z ^ n)
    (ha : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      (n : ℤ) ∣ mwOrderAt v a)
    (hb : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      (n : ℤ) ∣ mwOrderAt v b) :
    ClassGroup.mk K (mwRootIdealUnit (R := R) n c) =
      ClassGroup.mk K (mwRootIdealUnit n a) *
        ClassGroup.mk K (mwRootIdealUnit n b) := by
  let p : (FractionalIdeal R⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton R⁰ (z : K))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr z.ne_zero)
  have hunit : mwRootIdealUnit (R := R) n c =
      mwRootIdealUnit n a * mwRootIdealUnit n b * p := by
    apply Units.ext
    exact mwRootIdeal_mul_pow n hn a b c z hc ha hb
  rw [hunit, map_mul, map_mul, mwClassGroup_mk_spanSingleton, mul_one]

theorem mwRootClass_one {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) :
    ClassGroup.mk K (mwRootIdealUnit (R := R) (K := K) n 1) = 1 := by
  have hunit : mwRootIdealUnit (R := R) (K := K) n 1 = 1 := by
    apply Units.ext
    exact mwRootIdeal_one (R := R) (K := K) n
  rw [hunit, map_one]

/-- The hom from the `n`-Selmer group with no exceptional primes to the class group,
sending `x` to the class of `mwRootIdealUnit n` of a representative of `x`. -/
noncomputable def mwRootClassHom {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (hn : n ≠ 0) :
    @IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n →* ClassGroup R where
  toFun x := ClassGroup.mk K
    (mwRootIdealUnit (R := R) n (Quotient.out x.1))
  map_one' := by
    let q := QuotientGroup.mk'
      (powMonoidHom n : Kˣ →* Kˣ).range
    let e : @IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n := 1
    have hq : q (Quotient.out e.1) = q (1 : Kˣ) := by
      change (⟦Quotient.out e.1⟧ :
        Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = ⟦(1 : Kˣ)⟧
      rw [Quotient.out_eq e.1]
      rfl
    rcases (QuotientGroup.eq_iff_div_mem.mp hq) with ⟨z, hz⟩
    change z ^ n = Quotient.out e.1 / 1 at hz
    simp only [div_one] at hz
    have h := mwRootClass_mul_pow (R := R) n hn 1 1
      (Quotient.out e.1) z
      (by simpa only [one_mul] using hz.symm)
      (by intro v; simp [mwOrderAt]) (by intro v; simp [mwOrderAt])
    change ClassGroup.mk K
      (mwRootIdealUnit (R := R) n (Quotient.out e.1)) = 1
    rw [mwRootClass_one] at h
    exact h.trans (one_mul (1 : ClassGroup R))
  map_mul' x y := by
    rcases mwQuotientOut_mul x.1 y.1 with ⟨z, hz⟩
    exact mwRootClass_mul_pow (R := R) n hn
      (Quotient.out x.1) (Quotient.out y.1) (Quotient.out (x.1 * y.1)) z hz
      (mwOrderAt_dvd x) (mwOrderAt_dvd y)

theorem mwRootClassHom_ker_le_range_fromUnitLift
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (n : ℕ) (hn : 0 < n) :
    (mwRootClassHom (R := R) (K := K) n hn.ne').ker ≤
      (@IsDedekindDomain.selmerGroup.fromUnitLift R _ _ K _ _ _ n ⟨hn⟩).range := by
  classical
  let _ : Fact (0 < n) := ⟨hn⟩
  intro x hx
  let a : Kˣ := Quotient.out x.1
  let I : FractionalIdeal R⁰ K := mwRootIdeal (R := R) n a
  have hx' : ClassGroup.mk K
      (Units.mk0 I (mwRootIdeal_ne_zero (R := R) n a)) = 1 := by
    exact hx
  have hprincipal : (I : Submodule R K).IsPrincipal :=
    ClassGroup.mk_eq_one_iff.mp hx'
  rcases (FractionalIdeal.isPrincipal_iff I).mp hprincipal with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    apply (FractionalIdeal.spanSingleton_ne_zero_iff
      (R := R) (S := R⁰) (P := K)).mp
    rw [← hk]
    exact mwRootIdeal_ne_zero (R := R) n a
  let z : Kˣ := Units.mk0 k hk0
  have hpow : I ^ n = FractionalIdeal.spanSingleton R⁰ (a : K) := by
    exact mwRootIdeal_pow (R := R) n a (mwOrderAt_dvd x)
  have hspan : FractionalIdeal.spanSingleton R⁰ (k ^ n) =
      FractionalIdeal.spanSingleton R⁰ (a : K) := by
    rw [map_pow (FractionalIdeal.spanSingleton R⁰), ← hk]
    exact hpow
  rcases (FractionalIdeal.spanSingleton_eq_spanSingleton
    (R := R) (S := R⁰) (P := K)).mp hspan with ⟨u, hu⟩
  have hu' : algebraMap R K (u : R) * k ^ n = (a : K) := by
    simpa only [Units.smul_def, Algebra.smul_def] using hu
  have ha : a = Units.map (algebraMap R K : R →* K) u * z ^ n := by
    apply Units.ext
    change (a : K) = algebraMap R K (u : R) * k ^ n
    exact hu'.symm
  have hxq : x.1 =
      (IsDedekindDomain.selmerGroup.fromUnit (R := R) (K := K) u).1 := by
    let q := QuotientGroup.mk'
      (powMonoidHom n : Kˣ →* Kˣ).range
    calc
      x.1 = q a := (Quotient.out_eq x.1).symm
      _ = q (Units.map (algebraMap R K : R →* K) u * z ^ n) := by
        rw [ha]
      _ = q (Units.map (algebraMap R K : R →* K) u) := by
        rw [map_mul]
        have hzpow : q (z ^ n) = 1 := by
          apply (QuotientGroup.eq_one_iff _).mpr
          exact ⟨z, rfl⟩
        rw [hzpow]
        exact mul_one (q (Units.map (algebraMap R K : R →* K) u))
      _ = (IsDedekindDomain.selmerGroup.fromUnit
          (R := R) (K := K) u).1 := rfl
  let y := (QuotientGroup.mk'
    (powMonoidHom n : Rˣ →* Rˣ).range) u
  refine ⟨y, ?_⟩
  calc
    (@IsDedekindDomain.selmerGroup.fromUnitLift
        R _ _ K _ _ _ n ⟨hn⟩) y =
        IsDedekindDomain.selmerGroup.fromUnit (R := R) (K := K) u := by
      change QuotientGroup.kerLift
        (IsDedekindDomain.selmerGroup.fromUnit (R := R) (K := K))
        ((QuotientGroup.quotientMulEquivOfEq
          (IsDedekindDomain.selmerGroup.fromUnit_ker
            (R := R) (K := K))).symm
          ((QuotientGroup.mk' (powMonoidHom n : Rˣ →* Rˣ).range) u)) = _
      change QuotientGroup.kerLift
        (IsDedekindDomain.selmerGroup.fromUnit (R := R) (K := K))
        ((QuotientGroup.quotientMulEquivOfEq
          (IsDedekindDomain.selmerGroup.fromUnit_ker
            (R := R) (K := K))).symm
          (QuotientGroup.mk u)) = _
      rw [show (QuotientGroup.quotientMulEquivOfEq
          (IsDedekindDomain.selmerGroup.fromUnit_ker
            (R := R) (K := K))).symm
          (QuotientGroup.mk u) = QuotientGroup.mk u by rfl,
        QuotientGroup.kerLift_mk]
    _ = x := by
      apply Subtype.ext
      exact hxq.symm

theorem mwSelmerEmptyFinite {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite (ClassGroup R)] [Group.FG Rˣ] (n : ℕ) (hn : 0 < n) :
    Finite (@IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n) := by
  classical
  let _ : Fact (0 < n) := ⟨hn⟩
  let _ : Fintype (ClassGroup R) := Fintype.ofFinite _
  let _ := Subgroup.finiteIndex_range_powMonoidHom_of_fg Rˣ hn.ne'
  let _ : Finite (Rˣ ⧸ (powMonoidHom n : Rˣ →* Rˣ).range) :=
    Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Rˣ ⧸ (powMonoidHom n : Rˣ →* Rˣ).range) :=
    Fintype.ofFinite _
  let _ : Fintype
      (@IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n) :=
    Group.fintypeOfKerLeRange
      (IsDedekindDomain.selmerGroup.fromUnitLift (R := R) (K := K))
      (mwRootClassHom (R := R) (K := K) n hn.ne')
      (mwRootClassHom_ker_le_range_fromUnitLift (R := R) (K := K) n hn)
  infer_instance

theorem mwSelmerFiniteOfEmpty {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)} {n : ℕ}
    [Finite (@IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n)]
    (hS : S.Finite) (hn : 0 < n) :
    Finite (@IsDedekindDomain.selmerGroup R _ _ K _ _ _ S n) := by
  classical
  let _ := hS.to_subtype
  let _ : NeZero n := ⟨hn.ne'⟩
  let f := IsDedekindDomain.selmerGroup.valuation
    (R := R) (K := K) (S := S) (n := n)
  rw [MonoidHom.finite_iff_finite_ker_range f]
  constructor
  · exact Finite.of_injective
      (fun x : f.ker =>
        (⟨x.1.1, by
          have hx : x.1 ∈
              (@IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n).subgroupOf
                (@IsDedekindDomain.selmerGroup R _ _ K _ _ _ S n) := by
            rw [← IsDedekindDomain.selmerGroup.valuation_ker_eq]
            exact x.2
          exact hx⟩ : @IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n))
      (by
        intro x y hxy
        apply Subtype.ext
        apply Subtype.ext
        exact congr_arg
          (fun z : @IsDedekindDomain.selmerGroup R _ _ K _ _ _ ∅ n => z.1) hxy)
  · exact Finite.of_injective
      (fun x : f.range =>
        (x.1 : S → Multiplicative (ZMod n)))
      (by intro x y hxy; exact Subtype.ext hxy)

/-- Finiteness of finite-set Selmer groups over a number field: for every
finite set `S` of height-one primes of the ring of integers and every
`0 < n`, the `S`-Selmer group `selmerGroup S n` is finite. -/
theorem finite_selmerGroup
    {F : Type*} [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (n : ℕ) (hn : 0 < n) :
    Finite (@IsDedekindDomain.selmerGroup (𝓞 F) _ _ F _ _ _ S n) := by
  let _ : Group.FG (𝓞 F)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  let _ : Finite (@IsDedekindDomain.selmerGroup
      (𝓞 F) _ _ F _ _ _ ∅ n) :=
    mwSelmerEmptyFinite (R := 𝓞 F) (K := F) n hn
  exact mwSelmerFiniteOfEmpty (R := 𝓞 F) (K := F) hS hn

end MathlibExt.RingTheory.DedekindDomain.SelmerGroup
