/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.SmallImaginaryQuadraticClassNumbers
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic

namespace MetaMathlibExt
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors
private abbrev R := QuadraticAlgebra ℤ (-6) 1
private abbrev w : R := ⟨0, 1⟩
private abbrev beta : R := 1 + w
private lemma sqfree : Squarefree (-23 : ℤ) := by
  rw [← Int.squarefree_natAbs]; exact (by decide : Nat.Prime 23).squarefree
variable {K : Type*} [Field K] [NumberField K]
private lemma basisEquiv (hk : Module.finrank ℚ K = 2) {θ : K} (ht : θ ^ 2 = -23) :
    ∃ e : R ≃ₐ[ℤ] 𝓞 K, (e w : K) = (1 + θ) / 2 := by
  let v := (1 + θ) / 2
  have ring (x : K) : x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * v := by
    simpa only [show (-23 : ℤ) % 4 = 1 by decide, ite_true, Int.cast_neg, Int.cast_ofNat] using
      NumberField.mem_integralClosure_iff_of_sq_eq hk (m := -23) (by simpa using ht) sqfree
          (by decide) x
  let u : 𝓞 K := ⟨v, (ring v).mpr ⟨0, 1, by simp⟩⟩
  have rel : u * u = (-6 : ℤ) • (1 : 𝓞 K) + (1 : ℤ) • u := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    apply Subtype.ext
    push_cast
    change v * v = (-6 : K) * 1 + 1 * v
    dsimp [v]
    linear_combination ht / 4
  let f : R →ₐ[ℤ] 𝓞 K := QuadraticAlgebra.lift ⟨u, rel⟩
  have form (x : R) : (f x : K) = x.re + x.im * v := by
    change (((x.re • (1 : 𝓞 K) + x.im • u : 𝓞 K) : K)) = _
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]; rfl
  have independent (a b : ℤ) (h : (a : K) + b * v = 0) : a = 0 ∧ b = 0 := by
    have h1 : (b : K) * θ = -(2 * a + b) := by dsimp [v] at h; linear_combination 2 * h
    have h2 : ((2 * a + b : ℤ) : K) ^ 2 + 23 * (b : K) ^ 2 = 0 := by
      push_cast; rw [← neg_sq, ← h1, mul_pow, ht]; ring
    have h3 : (2 * a + b) ^ 2 + 23 * b ^ 2 = 0 := by exact_mod_cast h2
    have b0 : b = 0 := by by_contra hb; nlinarith [sq_nonneg (2 * a + b), sq_pos_of_ne_zero hb]
    subst b
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  have inj : Function.Injective f := by
    intro x y h; have h' := congrArg (fun t : 𝓞 K => (t : K)) h
    rw [form, form] at h'
    have e := independent (x.re - y.re) (x.im - y.im) (by push_cast; linear_combination h')
    exact QuadraticAlgebra.ext (sub_eq_zero.mp e.1) (sub_eq_zero.mp e.2)
  have onto : Function.Surjective f := by
    intro x; obtain ⟨a, b, h⟩ := (ring x.val).mp x.property
    exact ⟨⟨a, b⟩, Subtype.ext ((form ⟨a, b⟩).trans h.symm)⟩
  exact ⟨AlgEquiv.ofBijective f ⟨inj, onto⟩, by change ((f w : 𝓞 K) : K) = v; rw [form]; simp⟩
private lemma normSmall {x : R} (h : x.norm.natAbs ≤ 2) : x.im = 0 := by
  have h' : x.norm ≤ 2 := by omega
  rw [QuadraticAlgebra.norm_def] at h'; by_contra hn
  nlinarith [sq_nonneg (2 * x.re + x.im), sq_pos_of_ne_zero hn]
omit [NumberField K] in
private lemma units (e : R ≃ₐ[ℤ] 𝓞 K) (u : (𝓞 K)ˣ) : u.val = 1 ∨ u.val = -1 := by
  let x := e.symm u.val
  have h := Int.isUnit_iff.mp (u.isUnit.map e.symm.toRingHom |>.map QuadraticAlgebra.norm)
  change x.norm = 1 ∨ x.norm = -1 at h
  have hi : x.im = 0 := normSmall (by rcases h with h|h <;> simp [h])
  have r : x.re = 1 ∨ x.re = -1 := by
    rw [QuadraticAlgebra.norm_def, hi] at h; rcases h with h|h <;> first
      | exact mul_self_eq_one_iff.mp (by linarith)
      | nlinarith [sq_nonneg x.re]
  have xv : x = 1 ∨ x = -1 := r.imp (fun a => QuadraticAlgebra.ext a hi) (fun a =>
      QuadraticAlgebra.ext a (by change x.im = -0; simpa using hi))
  rcases xv with a|a
  · left; simpa [x] using congrArg e a
  · right; simpa [x] using congrArg e a

private abbrev S {A : Type*} [CommRing A] (x : A) : Ideal A := Ideal.span {x}
private lemma prodPair {T : Type*} [CommRing T] (a b c d : T) :
    (S a ⊔ S b) * (S c ⊔ S d) = (S (a * c) ⊔ S (a * d)) ⊔ (S (b * c) ⊔ S (b * d)) := by
  simp only [Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]; ac_rfl
private lemma relations (e : R ≃ₐ[ℤ] 𝓞 K) :
    let x := e beta; let y := 3 - x
    let P := S (2 : 𝓞 K) ⊔ S x; let Q := S (2 : 𝓞 K) ⊔ S y
    P * Q = S 2 ∧ P ^ 3 = S x ∧ P ≠ Q ∧ P.absNorm = 2 ∧ Q.absNorm = 2 ∧ ¬P.IsPrincipal := by
  let x := e beta; let y := 3 - x
  let P := S (2 : 𝓞 K) ⊔ S x; let Q := S (2 : 𝓞 K) ⊔ S y
  have mulxy : x * y = 8 := by
    change e beta * (3 - e beta) = 8
    rw [← map_ofNat e 3, ← map_sub, ← map_mul, ← map_ofNat e 8]
    exact congrArg e (by decide : beta * (3 - beta) = 8)
  have cube : x ^ 3 = x - 24 := by
    change (e beta) ^ 3 = e beta - 24; rw [←map_pow, ←map_ofNat e 24, ←map_sub]; exact
        congrArg e (by decide : beta ^ 3 = beta - 24)
  have p2 : (2 : 𝓞 K) ∈ P := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have q2 : (2 : 𝓞 K) ∈ Q := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have px : x ∈ P := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have qy : y ∈ Q := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have pq : P * Q = S 2 := by
    apply le_antisymm
    · change (S _ ⊔ S _) * (S _ ⊔ S _) ≤ _; rw [prodPair, mulxy]
      simp only [sup_le_iff, Ideal.span_singleton_le_span_singleton]
      exact ⟨⟨dvd_mul_right .., dvd_mul_right ..⟩, dvd_mul_left .., ⟨4, by norm_num⟩⟩
    · apply Ideal.span_le.mpr; rintro _ ⟨rfl⟩
      have t := (P * Q).sub_mem ((P * Q).add_mem (Ideal.mul_mem_mul p2 qy)
          (Ideal.mul_mem_mul px q2)) (Ideal.mul_mem_mul p2 q2)
      change (2 : 𝓞 K) ∈ P * Q; convert t using 1; dsimp [y]; ring
  have p3 : P ^ 3 = S x := by
    apply le_antisymm
    · change (S _ ⊔ S _) ^ 3 ≤ _; rw [pow_succ, pow_two, prodPair]
      simp only [Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
          sup_le_iff, Ideal.span_singleton_le_span_singleton]
      have dv : x ∣ 2 * 2 * 2 := ⟨y, by rw [mulxy]; norm_num⟩
      exact ⟨⟨⟨dv, dvd_mul_of_dvd_left (dvd_mul_left ..) _⟩, dvd_mul_of_dvd_left
          (dvd_mul_right ..) _, dvd_mul_of_dvd_left (dvd_mul_left ..) _⟩, ⟨dvd_mul_left ..,
          dvd_mul_left ..⟩, dvd_mul_left .., dvd_mul_left ..⟩
    · apply Ideal.span_le.mpr; rintro _ ⟨rfl⟩
      have a := Ideal.pow_mem_pow px 3; have b := Ideal.pow_mem_pow p2 3
      have t := (P ^ 3).add_mem a ((P ^ 3).mul_mem_left 3 b)
      change x ∈ P ^ 3; convert t using 1; rw [cube]; ring
  have normx : (S x).absNorm = 8 := by
    rw [Ideal.absNorm_span_singleton, show Algebra.norm ℤ x = Algebra.norm ℤ beta from
        Algebra.norm_eq_of_algEquiv e beta]
    change (LinearMap.det (DistribSMul.toLinearMap ℤ R beta)).natAbs = _
    rw [QuadraticAlgebra.det_toLinearMap_eq_norm]; decide
  have np := congrArg Ideal.absNorm p3; rw [map_pow, normx] at np
  have nP : P.absNorm = 2 := by
    exact Nat.pow_left_injective (by decide : 3 ≠ 0) (show P.absNorm ^ 3 = 2 ^ 3 by simpa using np)
  have nq := congrArg Ideal.absNorm pq; rw [map_mul, nP] at nq
  have dgr : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [← e.toLinearEquiv.finrank_eq]
    simpa using Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-6 : ℤ) 1)
  have norm2 : (S (2 : 𝓞 K)).absNorm = 4 := by
    simpa [dgr] using Ideal.absNorm_span_natCast (S := 𝓞 K) 2
  have nQ : Q.absNorm = 2 := by omega
  have ne : P ≠ Q := by
    intro eq; have m := P.sub_mem (P.add_mem px (eq ▸ qy)) p2
    have one : (1 : 𝓞 K) ∈ P := by convert m using 1; dsimp [y]; ring
    have pn := Ideal.absNorm_eq_one_iff.mpr ((Ideal.eq_top_iff_one _).mpr one); omega
  refine ⟨pq, p3, ne, nP, nQ, ?_⟩; rintro ⟨a, ha⟩
  obtain ⟨z, rfl⟩ := e.surjective a
  change P = S (e z) at ha
  rw [ha, Ideal.absNorm_span_singleton, Algebra.norm_eq_of_algEquiv] at nP
  change (LinearMap.det (DistribSMul.toLinearMap ℤ R z)).natAbs = 2 at nP
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm] at nP
  have h0 := normSmall nP.le; rw [QuadraticAlgebra.norm_def, h0] at nP
  simp only [mul_zero, sub_zero, add_zero, Int.natAbs_mul] at nP; by_cases h : z.re.natAbs ≤ 1
  · interval_cases z.re.natAbs <;> simp_all
  · nlinarith [Nat.mul_le_mul (show 2 ≤ z.re.natAbs by omega) (show 2 ≤ z.re.natAbs by omega)]

private noncomputable def valP (p : HeightOneSpectrum (𝓞 K)) (u : Kˣ) : ℤ :=
  count K p (spanSingleton (𝓞 K)⁰ (u : K))
private noncomputable def idealUnit (p : HeightOneSpectrum (𝓞 K)) :=
  FractionalIdeal.mk0 K (⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩ : (Ideal (𝓞 K))⁰)
private noncomputable abbrev F := FractionalIdeal (𝓞 K)⁰ K
private lemma pidOfOne (p : HeightOneSpectrum (𝓞 K)) (np : ¬p.asIdeal.IsPrincipal)
    (hc : Nat.card (ClassGroup (𝓞 K)) = 3) {β : 𝓞 K} (hp : p.asIdeal ^ 3 = S β) :
    IsPrincipalIdealRing (Localization.Away β) := by
  classical
  let A := Localization.Away β
  let f := algebraMap (𝓞 K) A
  let P : (Ideal (𝓞 K))⁰ := ⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero p.ne_bot⟩
  have mp : p.asIdeal.map f = ⊤ := by
    have v := IsLocalization.Away.algebraMap_isUnit (S := A) β
    have eq : (p.asIdeal.map f) ^ 3 = ⊤ := by
      rw [← Ideal.map_pow, hp, Ideal.map_span, Set.image_singleton,
          Ideal.span_singleton_eq_top.mpr v]
    apply top_unique; rw [←eq]; exact Ideal.pow_le_self (by decide)
  have primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
  have nz : ClassGroup.mk0 P ≠ 1 := mt (ClassGroup.mk0_eq_one_iff P.2).mp np
  refine ⟨fun J => ?_⟩
  let I := J.under (𝓞 K)
  have mj : I.map f = J := IsLocalization.map_under (Submonoid.powers β) A J
  by_cases hz : I = ⊥
  · rw [←mj, hz, Ideal.map_bot]; exact ⟨0, by simp⟩
  let I' : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hz⟩
  obtain ⟨n, hn⟩ := mem_powers_of_prime_card hc nz (g' := (ClassGroup.mk0 I')⁻¹)
  change ClassGroup.mk0 P ^ n = (ClassGroup.mk0 I')⁻¹ at hn
  have v : ClassGroup.mk0 (I'*P ^ n) = 1 := by rw [map_mul, map_pow, hn, mul_inv_cancel]
  obtain ⟨a, ha⟩ := (ClassGroup.mk0_eq_one_iff _).mp v
  change I * p.asIdeal ^ n = S a at ha
  have eq := congrArg (Ideal.map f) ha
  rw [Ideal.map_mul, Ideal.map_pow, mp, ← Ideal.one_eq_top, one_pow, mul_one, mj,
      Ideal.map_span, Set.image_singleton] at eq
  exact ⟨_, eq⟩
open scoped Classical in
private lemma evalCounts (p q : HeightOneSpectrum (𝓞 K)) (t b : Kˣ)
    (ht : toPrincipalIdeal (𝓞 K) K t = idealUnit p * idealUnit q)
    (hb : toPrincipalIdeal (𝓞 K) K b = idealUnit p ^ 3) (a j : ℤ) :
    ∀ v : HeightOneSpectrum (𝓞 K), valP v (t ^ a * b ^ j) =
      a * ((if v = p then 1 else 0) + (if v = q then 1 else 0)) + j * (3 * (if v = p then 1
          else 0)) := by
  classical
  intro v
  unfold valP; rw [← coe_toPrincipalIdeal]
  rw [map_mul, map_zpow, map_zpow, ht, hb, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val,
    count_mul K v (zpow_ne_zero _ (Units.ne_zero _)) (zpow_ne_zero _ (Units.ne_zero _)),
        count_zpow, count_zpow, Units.val_mul, Units.val_pow_eq_pow_val,
    count_mul K v (Units.ne_zero _) (Units.ne_zero _), count_pow]
  simp [idealUnit, count_maximal, eq_comm]
private lemma classify (e : R ≃ₐ[ℤ] 𝓞 K) (p q : HeightOneSpectrum (𝓞 K)) (ne : p ≠ q)
    (np : ¬p.asIdeal.IsPrincipal) (u t b : Kˣ)
    (ht : toPrincipalIdeal (𝓞 K) K t = idealUnit p * idealUnit q)
    (hb : toPrincipalIdeal (𝓞 K) K b = idealUnit p ^ 3)
    (support : ∀ v, v ≠ p → v ≠ q → valP v u = 0) :
    ∃ k : ℤ, valP p u = valP q u + 3 * k ∧
      (u = t ^ (valP q u) * b ^ k ∨ u = -(t ^ (valP q u) * b ^ k)) := by
  classical
  let T := toPrincipalIdeal (𝓞 K) K
  let a := valP q u; let j := valP p u - a
  have uniq (i l : F (K := K)) (hi : i ≠ 0) (hl : l ≠ 0) (h : ∀ v, count K v i = count K v
      l) : i = l := by
    rw [← finprod_heightOneSpectrum_factorization' K hi,
      ← finprod_heightOneSpectrum_factorization' K hl]
    simp_rw [h]
  have ei : T u = (idealUnit p) ^ j * (T t) ^ a := by
    apply Units.ext; apply uniq _ _ (Units.ne_zero _) (Units.ne_zero _); intro v
    change count K v ((toPrincipalIdeal _ K u).val) = count K v ((idealUnit p ^ j *
        toPrincipalIdeal _ K t ^ a).val)
    rw [coe_toPrincipalIdeal, ht, Units.val_mul, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val,
      count_mul K v (zpow_ne_zero _ (Units.ne_zero _)) (zpow_ne_zero _ (Units.ne_zero _)),
          count_zpow, count_zpow,
      Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _)]
    change valP v u = j * count K v (p.asIdeal : F) + a * (count K v (p.asIdeal : F) +
        count K v (q.asIdeal : F))
    rw [count_maximal, count_maximal]; by_cases h : v = p
    · subst v; simp [a, j, ne.symm]
    · by_cases h' : v = q
      · subst v; simp [a, j, ne]
      · simp [Ne.symm h, Ne.symm h', support v h h']
  have trivialClass (x : Kˣ) : ClassGroup.mk K (T x) = 1 := by
    apply ClassGroup.mk_eq_one_iff.mpr
    refine ⟨(x : K), ?_⟩
    simp [T, coe_toPrincipalIdeal, coeToSubmodule_spanSingleton]
  let P := idealUnit p; let c := ClassGroup.mk K P
  have nz : c ≠ 1 := by
    simpa [c, P, idealUnit] using mt (ClassGroup.mk0_eq_one_iff
        (mem_nonZeroDivisors_of_ne_zero p.ne_bot)).mp np
  have cube : c ^ 3 = 1 := by rw [← map_pow, ←hb]; exact trivialClass b
  have ord : orderOf c = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (orderOf_dvd_of_pow_eq_one cube) |>.resolve_left (mt orderOf_eq_one_iff.mp nz)
  have cj := congrArg (ClassGroup.mk K) ei
  rw [trivialClass, map_mul, map_zpow, map_zpow, trivialClass, one_zpow, mul_one] at cj
  have dv : (3 : ℤ) ∣ j := by
    have ex : (orderOf c : ℤ) ∣ j := orderOf_dvd_iff_zpow_eq_one.mpr cj.symm
    simpa only [ord, Nat.cast_ofNat] using ex
  obtain ⟨k, hk⟩ := dv
  have same : T u = T (t ^ a * b ^ k) := by
    rw [ei, hk, map_mul, map_zpow, map_zpow, hb, mul_comm, zpow_mul]; simp
  have sp := (toPrincipalIdeal_eq_iff.mp same).trans (coe_toPrincipalIdeal _)
  obtain ⟨z, hz⟩ := spanSingleton_eq_spanSingleton.mp sp
  have signs := units e z
  refine ⟨k, by dsimp [j, a] at hk ⊢; omega, ?_⟩
  change (algebraMap (𝓞 K) K z.val) * (u : K) = _ at hz
  rcases signs with h|h
  · left; apply Units.ext; simpa [h, a] using hz
  · right; apply Units.ext; simpa [h, a, neg_eq_iff_eq_neg] using hz

private noncomputable def imageUnits (d : 𝓞 K) (hn : (d : K) ≠ 0) : Subgroup Kˣ :=
  (Units.map (IsLocalization.Away.lift (S := Localization.Away d) (g := algebraMap (𝓞 K) K) d
    (isUnit_iff_ne_zero.mpr hn)).toMonoidHom).range
private lemma locVal (d : 𝓞 K) (hd : (d : K) ≠ 0) (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ)
    (hu : u ∈ imageUnits d hd) (zero : valP v (Units.mk0 (d : K) hd) = 0) : valP v u = 0 := by
  let A := Localization.Away d
  let f := IsLocalization.Away.lift (S := A) (g := algebraMap (𝓞 K) K) d (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨y, hy⟩ := hu; change Units.map f.toMonoidHom y = u at hy; subst u
  have nn (t : Aˣ) : 0 ≤ valP v (Units.map f.toMonoidHom t) := by
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj d t.val
    have hh := congrArg f h; simp only [map_mul, map_pow, IsLocalization.Away.lift_eq, f] at hh
    have eq : spanSingleton (𝓞 K)⁰ (f t.val) * spanSingleton (𝓞 K)⁰ (d : K) ^ n =
        ((S a : Ideal (𝓞 K)) : F) := by
      rw [coeIdeal_span_singleton, ←map_pow, ←map_mul]; exact congrArg _ hh
    have nz : f t.val ≠ 0 := (Units.map f.toMonoidHom t).ne_zero
    change 0 ≤ count K v (spanSingleton _ (f t.val))
    change count K v (spanSingleton _ (d : K)) = 0 at zero
    have cnt := congrArg (count K v) eq; rw [count_mul K v (spanSingleton_ne_zero_iff.mpr nz)
      (pow_ne_zero _ (spanSingleton_ne_zero_iff.mpr hd)), count_pow, zero, mul_zero,
          add_zero] at cnt
    rw [cnt]; exact count_coeIdeal_nonneg ..
  have h₀ := nn y; have h₁ := nn y⁻¹; rw [map_inv] at h₁
  unfold valP at h₁; rw [Units.val_inv_eq_inv_val] at h₁
  rw [←spanSingleton_inv, count_inv] at h₁; unfold valP at h₀ ⊢; omega
omit [NumberField K] in
private lemma inImage {d a : 𝓞 K} (hn : (d : K) ≠ 0) (ha : (a : K) ≠ 0) (h : ∃ n : ℕ, a ∣ d ^ n) :
    Units.mk0 (a : K) ha ∈ imageUnits d hn := by
  let A := Localization.Away d
  have ux : IsUnit (algebraMap (𝓞 K) A a) := (IsLocalization.Away.algebraMap_isUnit_iff d).mpr h
  refine ⟨ux.unit, Units.ext ?_⟩
  change IsLocalization.Away.lift d _ ux.unit.val = _
  rw [ux.unit_spec, IsLocalization.Away.lift_eq]
  rfl
omit [NumberField K] in
private lemma minusImage {d : 𝓞 K} (hn : (d : K) ≠ 0) : (-1 : Kˣ) ∈ imageUnits d hn := by
  refine ⟨-1, Units.ext ?_⟩
  change IsLocalization.Away.lift d _ (-1 : Localization.Away d) = -1
  simp
private lemma valNeg (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) : valP v (-u) = valP v u := by
  unfold valP; change count K v (spanSingleton _ (-(u : K))) = _
  congr 1; apply spanSingleton_eq_spanSingleton.mpr; exact ⟨-1, by simp⟩
private lemma oneNeg {a : Kˣ} : a ≠ -a := by
  intro h; have z := congrArg Units.val h; change (a : K) = -(a : K) at z; exact a.ne_zero
      (by linear_combination (norm := ring) z/2)

private lemma coordinates (e : R ≃ₐ[ℤ] 𝓞 K) (p q : HeightOneSpectrum (𝓞 K)) (ne : p ≠ q)
    (np : ¬p.asIdeal.IsPrincipal) (β : 𝓞 K) (hn : (β : K) ≠ 0) (bd : β ∣ (2 : 𝓞 K) ^ 3)
    (p2 : p.asIdeal * q.asIdeal = S 2) (p3 : p.asIdeal ^ 3 = S β) :
    let t := Units.mk0 (2 : K) (by norm_num); let b := Units.mk0 (β : K) hn
    let code (s : Bool × ℤ × ℤ) := if s.1 then -(t ^ s.2.1 * b ^ s.2.2) else t ^ s.2.1 * b ^ s.2.2
    (∀ u, u ∈ imageUnits β hn ↔ ∃ j : ℤ, u = b ^ j ∨ u = -(b ^ j)) ∧
    (∀ u, u ∈ imageUnits (2 : 𝓞 K) (by norm_num) ↔ ∃! s, code s = u) ∧
    (∀ s, valP p (code s) = s.2.1 + 3 * s.2.2 ∧ valP q (code s) = s.2.1) ∧
    Set.range (fun u : imageUnits (2 : 𝓞 K) (by norm_num) => (valP p u.val, valP q u.val)) =
      {z : ℤ × ℤ | (3 : ℤ) ∣ z.1 - z.2} := by
  classical
  let t := Units.mk0 (2 : K) (by norm_num); let b := Units.mk0 (β : K) hn
  let code (s : Bool × ℤ × ℤ) := if s.1 then -(t ^ s.2.1 * b ^ s.2.2) else t ^ s.2.1 * b ^ s.2.2
  have ht : toPrincipalIdeal (𝓞 K) K t = idealUnit p * idealUnit q := by
    apply Units.ext
    rw [coe_toPrincipalIdeal, Units.val_mul]
    change spanSingleton _ (2 : K) = _
    have h := congrArg (fun I : Ideal (𝓞 K) => (I : F (K := K))) p2; rw [coeIdeal_mul,
        coeIdeal_span_singleton, map_ofNat] at h; exact h.symm
  have hb : toPrincipalIdeal (𝓞 K) K b = idealUnit p ^ 3 := by
    apply Units.ext
    rw [coe_toPrincipalIdeal, Units.val_pow_eq_pow_val]
    change spanSingleton _ (β : K) = _
    have h := congrArg (fun I : Ideal (𝓞 K) => (I : F (K := K))) p3; rw [coeIdeal_pow,
        coeIdeal_span_singleton] at h; exact h.symm
  have ct (v : HeightOneSpectrum (𝓞 K)) : valP v t = (if v = p then 1 else 0) + (if v = q
      then 1 else 0) := by
    simpa using evalCounts p q t b ht hb 1 0 v
  have cb (v : HeightOneSpectrum (𝓞 K)) : valP v b = 3 * (if v = p then 1 else 0) := by
    simpa using evalCounts p q t b ht hb 0 1 v
  have eval (s : Bool × ℤ × ℤ) : valP p (code s) = s.2.1 + 3 * s.2.2 ∧ valP q (code s) = s.2.1 := by
    rcases s with ⟨i, a, j⟩
    cases i <;> simp [code, valNeg, evalCounts p q t b ht hb, ne, Ne.symm ne, mul_comm]
  have it : t ∈ imageUnits (2 : 𝓞 K) (by norm_num) := inImage (d := (2 : 𝓞 K)) (a := 2) (by
      norm_num) (by norm_num) ⟨1, by simp⟩
  have ib : b ∈ imageUnits (2 : 𝓞 K) (by norm_num) := inImage (d := (2 : 𝓞 K)) (a := β) (by
      norm_num) hn ⟨3, bd⟩
  have codes (s) : code s ∈ imageUnits (2 : 𝓞 K) (by norm_num) := by
    have h := (imageUnits (2 : 𝓞 K) (by norm_num)).mul_mem (Subgroup.zpow_mem _ it s.2.1)
        (Subgroup.zpow_mem _ ib s.2.2)
    dsimp [code]; split_ifs
    · simpa using (imageUnits (2 : 𝓞 K) (by norm_num)).mul_mem (minusImage _) h
    · exact h
  have inj : Function.Injective code := by
    rintro ⟨i, a, j⟩ ⟨i', a', j'⟩ h
    obtain ⟨pa, qa⟩ := eval (i, a, j); obtain ⟨pb, qb⟩ := eval (i', a', j'); rw [h] at pa qa
    dsimp only at pa qa pb qb; obtain rfl : a = a' := qa.symm.trans qb
    obtain rfl : j = j' := by omega
    cases i <;> cases i' <;> first | rfl | exact ((oneNeg h).elim) | exact ((oneNeg h.symm).elim)
  refine ⟨?_, ?_, eval, ?_⟩
  · intro u; constructor
    · intro hu
      have out (v) (hv : v ≠ p) : valP v u = 0 := locVal β hn v u hu (by
        change valP v b = 0; simp [cb v, hv])
      obtain ⟨j, _, h⟩ := classify e p q ne np u t b ht hb (fun v h _ => out v h)
      exact ⟨j, by simpa [out q (Ne.symm ne)] using h⟩
    · rintro ⟨j, rfl|rfl⟩
      · exact Subgroup.zpow_mem _ (inImage hn hn ⟨1, by simp⟩) _
      · simpa using (imageUnits β hn).mul_mem (minusImage _) (Subgroup.zpow_mem _ (inImage
          hn hn ⟨1, by simp⟩) j)
  · intro u; constructor
    · intro hu
      have out (v) (h : v ≠ p) (h' : v ≠ q) := locVal (2 : 𝓞 K) (by norm_num) v u hu
        (by change valP v t = 0; simp [ct v, h, h'])
      obtain ⟨j, _, h|h⟩ := classify e p q ne np u t b ht hb out
      · exact ⟨(false, valP q u, j), h.symm, fun s hs => inj (hs.trans h)⟩
      · exact ⟨(true, valP q u, j), h.symm, fun s hs => inj (hs.trans h)⟩
    · rintro ⟨s, rfl, _⟩; exact codes s
  · ext z; constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      obtain ⟨j, h, _⟩ := classify e p q ne np u t b ht hb (fun v h h' =>
        locVal (2 : 𝓞 K) (by norm_num) v u hu (by change valP v t = 0; simp [ct v, h, h']))
      exact ⟨j, by change valP p u - valP q u = 3 * j; omega⟩
    · rintro ⟨j, hj⟩; let s := (false, z.2, j); use ⟨code s, codes s⟩
      exact Prod.ext ((eval s).1.trans (by dsimp [s]; omega)) (eval s).2

private lemma shifts {A : Type*} [CommRing A] (a : A) :
    S 2 ⊔ S (a + 2) = S 2 ⊔ S a ∧ S 2 ⊔ S (2 - a) = S 2 ⊔ S a := by
  have mem₂ (b : A) : (2 : A) ∈ S 2 ⊔ S b := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have mem (b : A) : b ∈ S 2 ⊔ S b := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have lift {b c : A} (h : b ∈ S 2 ⊔ S c) : S 2 ⊔ S b ≤ S 2 ⊔ S c :=
    sup_le le_sup_left (Ideal.span_le.mpr (by rintro _ ⟨rfl⟩; exact h))
  exact ⟨le_antisymm (lift (Ideal.add_mem _ (mem a) (mem₂ a)))
    (lift (by simpa using Ideal.sub_mem _ (mem (a + 2)) (mem₂ (a + 2)))),
    le_antisymm (lift (Ideal.sub_mem _ (mem₂ a) (mem a)))
    (lift (by simpa using Ideal.sub_mem _ (mem₂ (2 - a)) (mem (2 - a))))⟩

/-- **The split dyadic primes and their unit lattice in the field of discriminant minus 23.**
Write $w=(1+\sqrt{-23})/2$ and $b=1+w$. The two primes above two are $(2,w-1)$ and $(2,w)$,
in that order. Their product is $(2)$ and the first prime cubed is $(b)$. Inverting the
first prime gives a principal ideal domain with units precisely $\pm b^j$. Inverting both
gives unique coordinates $\pm 2^a b^j$; their valuations are $(a+3j,a)$. Thus the two
valuations agree modulo three, and every pair satisfying that congruence occurs.

Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 7, Problem 6(a)–(d), p. 6,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet7.pdf#page=6>. The prime ordering,
generators and valuation lattice are derived here. -/
public theorem minus_twenty_three_split_two_s_unit_valuation_lattice
    (hk : Module.finrank ℚ K = 2) {θ : K} (ht : θ ^ 2 = -23) :
    ∃ (w : 𝓞 K) (p q : HeightOneSpectrum (𝓞 K)), (w : K) = (1 + θ)/2 ∧ p ≠ q ∧
      p.asIdeal = Ideal.span {2} ⊔ Ideal.span {w - 1} ∧ q.asIdeal = Ideal.span {2} ⊔
          Ideal.span {w} ∧
      let β := 1 + w
      p.asIdeal * q.asIdeal = Ideal.span {2} ∧ p.asIdeal ^ 3 = Ideal.span {β} ∧
      IsPrincipalIdealRing (Localization.Away β) ∧ ∃ hn : (β : K) ≠ 0,
      let U (z : 𝓞 K) (hz : (z : K) ≠ 0) := (Units.map (IsLocalization.Away.lift
        (S := Localization.Away z) (g := algebraMap (𝓞 K) K) z (isUnit_iff_ne_zero.mpr
            hz)).toMonoidHom).range
      let vt (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) := count K v (spanSingleton (𝓞 K)⁰ (u : K))
      let t := Units.mk0 (2 : K) (by norm_num); let b := Units.mk0 (β : K) hn
      let code (s : Bool × ℤ × ℤ) := if s.1 then -(t ^ s.2.1 * b ^ s.2.2) else t ^ s.2.1 * b ^ s.2.2
      (∀ u, u ∈ U β hn ↔ ∃ j : ℤ, u = b ^ j ∨ u = -(b ^ j)) ∧
      (∀ u, u ∈ U (2 : 𝓞 K) (by norm_num) ↔ ∃! s, code s = u) ∧
      (∀ s, vt p (code s) = s.2.1 + 3 * s.2.2 ∧ vt q (code s) = s.2.1) ∧
      Set.range (fun u : U (2 : 𝓞 K) (by norm_num) => (vt p u.val, vt q u.val)) =
        {z : ℤ × ℤ | (3 : ℤ) ∣ z.1 - z.2} := by
  obtain ⟨e, mark⟩ := basisEquiv hk ht
  let x := e beta; let y := 3 - x
  let P := S (2 : 𝓞 K) ⊔ S x; let Q := S (2 : 𝓞 K) ⊔ S y
  obtain ⟨pq, p3, ne, nP, nQ, np⟩ := relations e
  have hp : P.absNorm.Prime := nP ▸ (by decide : Nat.Prime 2)
  have hq : Q.absNorm.Prime := nQ ▸ (by decide : Nat.Prime 2)
  let p : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.isPrime_of_irreducible_absNorm hp,
    (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp hp.ne_zero |>
        mem_nonZeroDivisors_iff_ne_zero.mp)⟩
  let q : HeightOneSpectrum (𝓞 K) := ⟨Q, Ideal.isPrime_of_irreducible_absNorm hq,
    (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp hq.ne_zero |>
        mem_nonZeroDivisors_iff_ne_zero.mp)⟩
  have nb : (x : K) ≠ 0 := by
    apply RingOfIntegers.coe_ne_zero_iff.mpr; change e beta ≠ 0; exact (map_ne_zero_iff e
        e.injective).mpr (by decide)
  have n : p ≠ q := fun eq => ne (congrArg HeightOneSpectrum.asIdeal eq)
  have ex : x = 1 + e w := by change e (1 + w) = _; rw [map_add, map_one]
  have bd : x ∣ (2 : 𝓞 K) ^ 3 := by
    use e (3 - beta); rw [← map_mul, show beta * (3 - beta) = 8 by decide, map_ofNat]; norm_num
  have hc : Nat.card (ClassGroup (𝓞 K)) = 3 := by
    rw [Nat.card_eq_fintype_card]
    exact NumberField.classNumber_eq_three_of_sq_eq_neg_twentyThree hk ht
  refine ⟨e w, p, q, mark, n, ?_, ?_, pq, ?_, ?_, ?_⟩
  · change S 2 ⊔ S x = _; rw [show x = e w - 1 + 2 by rw [ex]; ring]; exact (shifts _).1
  · change S 2 ⊔ S y = _; rw [show y = 2 - e w by dsimp [y]; rw [ex]; ring]; exact (shifts _).2
  · simpa only [←ex] using p3
  · rw [←ex]; exact pidOfOne p np hc p3
  · rw [←ex]; exact ⟨nb, coordinates e p q n np x nb bd pq p3⟩
end MetaMathlibExt
