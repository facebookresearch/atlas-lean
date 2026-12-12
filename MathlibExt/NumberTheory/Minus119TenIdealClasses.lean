/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic

open NumberField Ideal QuadraticAlgebra Module
open scoped NumberField nonZeroDivisors

namespace MetaMathlibExt
namespace TenQuadraticClasses

private abbrev R := QuadraticAlgebra ℤ (-30) 1

private lemma sf : Squarefree (-119 : ℤ) := by
  rw [← Int.squarefree_natAbs]; decide +kernel

variable {K : Type*} [Field K] [NumberField K] {δ : K}

private lemma integers {δ : K} (hK : finrank ℚ K = 2) (hd : δ ^ 2 = -119) (x : K) :
    x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x = a + b * ((1+δ)/2) := by
  simpa using (NumberField.mem_integralClosure_iff_of_sq_eq hK (m := -119) (by simpa using hd)
    sf (by decide) x)

private noncomputable def w (hK : finrank ℚ K = 2) (hd : δ ^ 2 = -119) : 𝓞 K :=
  ⟨(1+δ)/2,(integers hK hd _).2 ⟨0,1,by simp⟩⟩

private lemma rel (hK : finrank ℚ K = 2) (hd : δ ^ 2 = -119) : (w hK hd) ^ 2 = w hK hd - 30 := by
  apply RingOfIntegers.ext
  change ((1+δ)/2)^2 = (1+δ)/2-30
  linear_combination hd / 4

private def value {S : Type*} [CommRing S] (z : S) (a b : ℤ) := (a:S) + b*z

private lemma norm_id {S : Type*} [CommRing S] (z : S) (h : z ^ 2 = z - 30) (a b : ℤ) :
    value z a b * value z (a+b) (-b) = ((a*a+a*b+30*b*b : ℤ) : S) := by
  simp only [value,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_ofNat]
  linear_combination -(b:S)^2*h

private lemma bij (hK : finrank ℚ K = 2) (hd : δ ^ 2 = -119) :
    ∃ e : R ≃ₐ[ℤ] 𝓞 K, ∀ a b : ℤ, e ⟨a,b⟩ = value (w hK hd) a b := by
  let z := w hK hd
  have hz := rel hK hd
  have he : z*z = (-30 : ℤ) • (1 : 𝓞 K) + (1 : ℤ) • z := by
    simp [← sq, z, hz]; ring
  let f : R →ₐ[ℤ] 𝓞 K := QuadraticAlgebra.lift ⟨z,he⟩
  have fv (a b : ℤ) : f ⟨a,b⟩ = value z a b := by simp [f,value,QuadraticAlgebra.lift_apply_apply]
  refine ⟨AlgEquiv.ofBijective f ⟨?_,?_⟩,fv⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ h
    rw [fv] at h
    have H := norm_id z hz a b
    rw [h,zero_mul] at H
    have hh : a*a+a*b+30*b*b = 0 := by exact_mod_cast H.symm
    have b0 : b=0 := by nlinarith [sq_nonneg (2*a+b),sq_nonneg b]
    subst b
    have a0 : a=0 := by simpa using hh
    subst a; rfl
  · intro y
    obtain ⟨a,b,h⟩ := (integers hK hd y.val).mp y.2
    exact ⟨⟨a,b⟩,by rw [fv]; exact RingOfIntegers.ext h.symm⟩

private lemma card_class (hK : finrank ℚ K = 2) (hd : δ ^ 2 = -119) :
    Nat.card (ClassGroup (𝓞 K)) = 10 := by
  have hD : discr K = -119 := by
    simpa using NumberField.discr_eq_of_sq_eq hK (m := -119) (by simpa using hd) sf (by decide)
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let s : ℂ := Complex.I * (Real.sqrt 119 : ℂ)
  have hs : s^2 = -119 := by
    simp [s,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt]
  have hh : σ δ ^ 2 = s^2 := by rw [hs,← map_pow,hd,map_neg,map_ofNat]
  obtain ⟨γ,hγ,hpos⟩ : ∃ γ : K, γ^2 = -119 ∧ σ γ = s := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with h | h
    · exact ⟨δ,hd,h⟩
    · exact ⟨-δ,by simpa using hd,by simp [h]⟩
  have h := NumberField.natCard_classGroup_integralClosure_eq_gaussClassNumber (D:=(-119:ℤ))
    (by decide) σ (by simpa using hγ : γ^2 = ((-119:ℤ):K)) (by simpa [s] using hpos)
    (fun x => by simpa [hD] using
      (NumberField.mem_integralClosure_iff_of_sq_eq_discr hK
        (δ := γ) (by simpa [hD] using hγ) x))
  exact h.trans (by decide +kernel)

private def pair {S : Type*} [CommRing S] (z : S) (m t : ℤ) : Ideal S := span {(m:S),z+t}

private lemma combination {S : Type*} [CommRing S] {I : Ideal S} {x y : S}
    (hx : x ∈ I) (hy : y ∈ I) (a b : ℤ) : (a:S)*x+b*y ∈ I :=
  I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)

private lemma pair_mem {S : Type*} [CommRing S] (z : S) (m t a b : ℤ) (h : m ∣ a - b * t) :
    value z a b ∈ pair z m t := by
  obtain ⟨k,hk⟩ := h
  have he : value z a b = (k:S)*m+b*(z+t) := by
    have H := congrArg (fun n : ℤ => (n : S)) hk
    push_cast at H; unfold value; linear_combination H
  rw [he]
  apply combination <;> apply Ideal.subset_span <;> simp

private lemma pair_mul {S : Type*} [CommRing S] (z : S) (hz : z ^ 2 = z - 30)
    (m t n u v x y q : ℤ) (h₁ : m * n ∣ m * (u - v)) (h₂ : m * n ∣ n * (t - v))
    (h₃ : m * n ∣ t * u - 30 - (t + u + 1) * v) (h₄ : x * m + y * n + q * (t + u + 1) = 1) :
    pair z m t * pair z n u = pair z (m*n) v := by
  let J := pair z m t * pair z n u
  have hmn : (m:S)*n ∈ J :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have ha : (m:S)*(z+u) ∈ J :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have hb : (z+t)*(n:S) ∈ J :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have hc : (z+t)*(z+u) ∈ J :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have H1 : m*n ∣ x*m*(u-v)+y*n*(t-v)+q*(t*u-30-(t+u+1)*v) :=
    dvd_add (dvd_add (by simpa [mul_assoc] using dvd_mul_of_dvd_right h₁ x)
      (by simpa [mul_assoc] using dvd_mul_of_dvd_right h₂ y)) (dvd_mul_of_dvd_right h₃ q)
  obtain ⟨k,hk⟩ := H1
  have hmid : (x:S)*((m:S)*(z+u))+y*((z+t)*n)+q*((z+t)*(z+u))-k*(m*n) = z+v := by
    have H := congrArg (fun n : ℤ => (n : S)) hk
    have H' := congrArg (fun n : ℤ => (n : S)) h₄
    push_cast at H H'
    linear_combination H + (z+v)*H' + (q:S)*hz
  apply le_antisymm
  · rw [pair,pair,Ideal.span_pair_mul_span_pair,Ideal.span_le]
    intro a h
    rcases h with (rfl|rfl|rfl|h)
    · exact_mod_cast (Ideal.subset_span (Set.mem_insert _ _) : ((m*n:ℤ):S) ∈ pair z (m*n) v)
    · convert pair_mem z (m*n) v (m*u) m (by convert h₁ using 1; ring) using 1; simp [value]; ring
    · convert pair_mem z (m*n) v (t*n) n (by convert h₂ using 1; ring) using 1; simp [value]; ring
    · obtain rfl := Set.mem_singleton_iff.mp h
      have eq : (z+t)*(z+u) = value z (t*u-30) (t+u+1) := by
        simp only [value,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_ofNat]
        linear_combination hz
      rw [eq]
      exact pair_mem z (m*n) v (t*u-30) (t+u+1) h₃
  · rw [pair,Ideal.span_le]
    rintro a (rfl|h)
    · simpa using hmn
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [← hmid]
      exact J.sub_mem (J.add_mem (combination ha hb x y) (J.mul_mem_left _ hc))
        (J.mul_mem_left _ hmn)

private lemma pair_principal {S : Type*} [CommRing S] (z : S) (hz : z ^ 2 = z - 30)
    (m v a b c d : ℤ) (h₁ : m = a * a + a * b + 30 * b * b) (h₂ : m ∣ a - b * v)
    (h₃ : a * c - 30 * b * d = v) (h₄ : a * d + b * c + b * d = 1) :
    pair z m v = span {value z a b} := by
  apply le_antisymm
  · rw [pair, Ideal.span_le]; rintro t (rfl|h)
    · apply Ideal.mem_span_singleton.mpr; exact ⟨value z (a+b) (-b),by rw [norm_id z hz,h₁]⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      apply Ideal.mem_span_singleton.mpr; refine ⟨value z c d,?_⟩
      have h3 := congrArg (fun n : ℤ => (n : S)) h₃
      have h4 := congrArg (fun n : ℤ => (n : S)) h₄
      push_cast at h3 h4; unfold value
      linear_combination -h3 - z*h4 - (b:S)*d*hz
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (pair_mem z m v a b h₂)

-- Ideal products in the integral basis.
private lemma relations {S : Type*} [CommRing S] (z : S) (hz : z ^ 2 = z - 30) :
    let P (m : ℤ) := pair z m 0
    P 2 ^ 5 = span {value z (-2) 1} ∧ P 3 ^ 10 = span {value z 87 40} ∧
      P 3 ^ 4 * P 2 = span {value z (-12) 1} ∧
      P 3 ^ 3 * pair z 5 (-1) = span {value z 3 2} ∧
      P 3 ^ 5 * pair z 7 (-4) = span {value z 33 4} ∧
      P 3 ^ 5 * pair z 17 (-9) = span {value z (-39) 10} := by
  dsimp only
  have h2_2 : pair z 2 0 ^ 2 = pair z 4 2 := by
    rw [show 2 = 1+1 by decide, pow_succ, pow_one]
    exact pair_mul z hz 2 0 2 0 2 0 0 1 (by decide) (by decide)
      (by decide) (by decide)
  have h2_3 : pair z 2 0 ^ 3 = pair z 8 6 := by
    rw [show 3 = 2+1 by decide, pow_succ, h2_2]
    exact pair_mul z hz 4 2 2 0 6 0 (-1) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h2_4 : pair z 2 0 ^ 4 = pair z 16 14 := by
    rw [show 4 = 3+1 by decide, pow_succ, h2_3]
    exact pair_mul z hz 8 6 2 0 14 0 (-3) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h2_5 : pair z 2 0 ^ 5 = pair z 32 30 := by
    rw [show 5 = 4+1 by decide, pow_succ, h2_4]
    exact pair_mul z hz 16 14 2 0 30 0 (-7) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_2 : pair z 3 0 ^ 2 = pair z 9 6 := by
    rw [show 2 = 1+1 by decide, pow_succ, pow_one]
    exact pair_mul z hz 3 0 3 0 6 0 0 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_3 : pair z 3 0 ^ 3 = pair z 27 15 := by
    rw [show 3 = 2+1 by decide, pow_succ, h3_2]
    exact pair_mul z hz 9 6 3 0 15 0 (-2) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_4 : pair z 3 0 ^ 4 = pair z 81 69 := by
    rw [show 4 = 3+1 by decide, pow_succ, h3_3]
    exact pair_mul z hz 27 15 3 0 69 0 (-5) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_5 : pair z 3 0 ^ 5 = pair z 243 69 := by
    rw [show 5 = 4+1 by decide, pow_succ, h3_4]
    exact pair_mul z hz 81 69 3 0 69 0 (-23) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_6 : pair z 3 0 ^ 6 = pair z 729 312 := by
    rw [show 6 = 5+1 by decide, pow_succ, h3_5]
    exact pair_mul z hz 243 69 3 0 312 0 (-23) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_7 : pair z 3 0 ^ 7 = pair z 2187 1041 := by
    rw [show 7 = 6+1 by decide, pow_succ, h3_6]
    exact pair_mul z hz 729 312 3 0 1041 0 (-104) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_8 : pair z 3 0 ^ 8 = pair z 6561 5415 := by
    rw [show 8 = 7+1 by decide, pow_succ, h3_7]
    exact pair_mul z hz 2187 1041 3 0 5415 0 (-347) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_9 : pair z 3 0 ^ 9 = pair z 19683 5415 := by
    rw [show 9 = 8+1 by decide, pow_succ, h3_8]
    exact pair_mul z hz 6561 5415 3 0 5415 0 (-1805) 1 (by decide) (by decide)
      (by decide) (by decide)
  have h3_10 : pair z 3 0 ^ 10 = pair z 59049 25098 := by
    rw [show 10 = 9+1 by decide, pow_succ, h3_9]
    exact pair_mul z hz 19683 5415 3 0 25098 0 (-1805) 1 (by decide) (by decide)
      (by decide) (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h2_5]
    exact pair_principal z hz 32 30 (-2) 1 0 (-1)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h3_10]
    exact pair_principal z hz 59049 25098 87 40 54 (-17)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h3_4]
    rw [pair_mul z hz 81 69 2 0 150 1 (-40) 0 (by decide) (by decide)
      (by decide) (by decide)]
    exact pair_principal z hz 162 150 (-12) 1 (-10) (-1)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h3_3]
    rw [pair_mul z hz 27 15 5 (-1) 69 (-2) 11 0 (by decide) (by decide)
      (by decide) (by decide)]
    exact pair_principal z hz 135 69 3 2 3 (-1)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h3_5]
    rw [pair_mul z hz 243 69 7 (-4) 1284 3 (-104) 0 (by decide) (by decide)
      (by decide) (by decide)]
    exact pair_principal z hz 1701 1284 33 4 28 (-3)
      (by decide) (by decide) (by decide) (by decide)
  · rw [h3_5]
    rw [pair_mul z hz 243 69 17 (-9) 3714 7 (-100) 0 (by decide) (by decide)
      (by decide) (by decide)]
    exact pair_principal z hz 4131 3714 (-39) 10 (-26) (-9)
      (by decide) (by decide) (by decide) (by decide)

private lemma conjugates {S : Type*} [CommRing S] (z : S) (hz : z ^ 2 = z - 30) :
    pair z 5 0 * pair z 5 (-1) = span {(5:S)} := by
  rw [pair,pair,span_pair_mul_span_pair]
  apply le_antisymm
  · rw [span_le]; intro x hx
    rcases hx with (rfl|rfl|rfl|h)
    · exact mem_span_singleton.mpr ⟨5,by norm_num⟩
    · exact mem_span_singleton.mpr ⟨z-1,by push_cast; ring⟩
    · exact mem_span_singleton.mpr ⟨z,by push_cast; ring⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      apply mem_span_singleton.mpr; refine ⟨-6,?_⟩
      push_cast; linear_combination hz
  · apply (span_singleton_le_iff_mem _).mpr
    have a : ((5:ℤ):S)*(z+(-1:ℤ)) ∈ span {((5:ℤ):S)*(5:ℤ), (5:ℤ)*(z+(-1:ℤ)),
        (z+(0:ℤ))*(5:ℤ), (z+(0:ℤ))*(z+(-1:ℤ))} := subset_span (by simp)
    have b : (z+(0:ℤ))*((5:ℤ):S) ∈ span {((5:ℤ):S)*(5:ℤ), (5:ℤ)*(z+(-1:ℤ)),
        (z+(0:ℤ))*(5:ℤ), (z+(0:ℤ))*(z+(-1:ℤ))} := subset_span (by simp)
    convert Ideal.sub_mem _ b a using 1; push_cast; ring

private lemma norm_pair (z : 𝓞 K) (e : R ≃ₐ[ℤ] 𝓞 K) (he : ∀ a b, e ⟨a, b⟩ = value z a b)
    (p : ℕ) [NeZero p] (t : ℤ) (ht : (-t : ZMod p) * (-t) = -30 + (-t)) :
    (pair z p t).absNorm = p := by
  let f : R →ₐ[ℤ] ZMod p := QuadraticAlgebra.lift ⟨-(t : ZMod p),by simpa using ht⟩
  let g := f.toRingHom.comp e.symm.toRingHom
  have v (a b : ℤ) : g (value z a b) = (a : ZMod p) - b*t := by
    rw [← he]; simp [g, f, QuadraticAlgebra.lift_apply_apply]; ring
  have sur : Function.Surjective g := by
    intro u; exact ⟨value z u.val 0,by simp [v]⟩
  have eq : pair z p t = RingHom.ker g := by
    apply le_antisymm
    · rw [pair,span_le]; rintro x (rfl|h)
      · change g ((p:ℤ):𝓞 K) = 0; simp
      · obtain rfl := Set.mem_singleton_iff.mp h
        have := v t 1; simpa [value,add_comm] using this
    · intro x hx
      obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
      rw [he] at hx ⊢
      apply pair_mem
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      change g (value z a b) = 0 at hx
      simpa [v] using hx
  rw [eq, Ideal.absNorm_eq_natCard,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,
    Nat.card_zmod]

private lemma absNormElt (z : 𝓞 K) (e : R ≃ₐ[ℤ] 𝓞 K) (he : ∀ a b, e ⟨a, b⟩ = value z a b)
    (a b : ℤ) : (span {value z a b}).absNorm = (a*a+a*b+30*b*b).natAbs := by
  rw [Ideal.absNorm_span_singleton,← he,Algebra.norm_eq_of_algEquiv]
  change (LinearMap.det (DistribSMul.toLinearMap ℤ R (⟨a,b⟩:R))).natAbs = _
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm,QuadraticAlgebra.norm_def]
  congr 1; ring

private lemma exclude (z : 𝓞 K) (e : R ≃ₐ[ℤ] 𝓞 K) (he : ∀ a b, e ⟨a, b⟩ = value z a b)
    {I : Ideal (𝓞 K)} (h : I.absNorm = 2 ∨ I.absNorm = 7) : ¬I.IsPrincipal := by
  rintro ⟨x,hx⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
  change I = span {e ⟨a,b⟩} at hx
  rw [hx,he,absNormElt z e he] at h
  have eq : 4*(a*a+a*b+30*b*b)=(2*a+b)^2+119*b^2 := by ring
  have nn : 0 ≤ a*a+a*b+30*b*b := by nlinarith [sq_nonneg b,sq_nonneg (2*a+b)]
  have hb : b=0 := by
    by_contra hn; have hpos : 0 < b^2 := sq_pos_of_ne_zero hn
    have hh : 1 ≤ b^2 := by omega
    rcases h with h|h <;> have H := congrArg (fun n : ℕ => (n:ℤ)) h <;>
      rw [Int.natCast_natAbs,abs_of_nonneg nn] at H <;> norm_num at H <;>
        nlinarith [sq_nonneg (2*a+b)]
  subst b
  simp only [mul_zero,add_zero] at h
  have small : -3 ≤ a ∧ a ≤ 3 := by
    rcases h with h|h <;> have H := congrArg (fun n : ℕ => (n:ℤ)) h <;>
      rw [Int.natCast_natAbs,abs_of_nonneg (mul_self_nonneg _)] at H <;> norm_num at H <;>
      constructor <;> by_contra! hn <;> nlinarith
  obtain ⟨hl,hu⟩ := small
  interval_cases a <;> norm_num at h

private lemma ram {S : Type*} [CommRing S] {z : S} (hz : z ^ 2 = z - 30)
    {p r u v h a b : ℤ} (h₁ : 1 - 2 * r = p * u) (h₂ : r * r - 30 = p * v)
    (h₃ : u * r + v = h) (h₄ : a * p + b * h = 1) : pair z p (-r) ^ 2 = span {(p:S)} := by
  let J := pair z p (-r)^2
  have hm (x y : S) (hx : x ∈ pair z p (-r)) (hy : y ∈ pair z p (-r)) : x*y ∈ J := by
    change x*y ∈ pair z p (-r)^2; rw [sq]; exact Ideal.mul_mem_mul hx hy
  have hp : (p:S) ∈ pair z p (-r) := subset_span (by simp)
  have hr : z-r ∈ pair z p (-r) := by simpa [pair,sub_eq_add_neg] using
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)) :
      z+((-r:ℤ):S) ∈ pair z p (-r))
  have h1 := congrArg (fun n : ℤ => (n:S)) h₁
  have h2 := congrArg (fun n : ℤ => (n:S)) h₂
  have h3 := congrArg (fun n : ℤ => (n:S)) h₃
  have h4 := congrArg (fun n : ℤ => (n:S)) h₄
  push_cast at h1 h2 h3 h4
  have eq : (z-r)*(z-r) = (p:S)*(u*z+v) := by linear_combination hz + z*h1 + h2
  apply le_antisymm
  · rw [sq,pair,span_pair_mul_span_pair,span_le]
    rintro x (rfl|rfl|rfl|h')
    · exact mem_span_singleton.mpr ⟨_,rfl⟩
    · exact mem_span_singleton.mpr ⟨_,rfl⟩
    · exact mem_span_singleton.mpr ⟨_,mul_comm ..⟩
    · obtain rfl := Set.mem_singleton_iff.mp h'
      exact mem_span_singleton.mpr ⟨_,by simpa [sub_eq_add_neg] using eq⟩
  · apply (span_singleton_le_iff_mem _).mpr
    have hh := J.sub_mem (hm _ _ hr hr) (J.mul_mem_left (u:S) (hm _ _ hp hr))
    have H : (z-r)*(z-r) - (u:S)*(p*(z-r)) = p*h := by rw [eq]; linear_combination (p:S)*h3
    rw [H] at hh
    have := combination (hm _ _ hp hp) hh a b
    convert this using 1
    linear_combination -(p:S)*h4

private lemma class_data {z : 𝓞 K} (hz : z ^ 2 = z - 30) (e : R ≃ₐ[ℤ] 𝓞 K)
    (he : ∀ a b, e ⟨a, b⟩ = value z a b) :
    let m : Fin 6 → ℕ := ![2,3,5,5,7,17]
    let t : Fin 6 → ℤ := ![0,0,0,-1,-4,-9]
    ∃ P : Fin 6 → (Ideal (𝓞 K))⁰, (∀ i, (P i).val = pair z (m i) (t i) ∧
      (P i).val.IsPrime ∧ (P i).val.absNorm = m i) ∧
      let g := ClassGroup.mk0 (P 1)
      orderOf g = 10 ∧ ClassGroup.mk0 (P 0) = g^6 ∧ ClassGroup.mk0 (P 2) = g^3 ∧
      ClassGroup.mk0 (P 4) = g^5 ∧ ClassGroup.mk0 (P 5) = g^5 := by
  intro m t
  have N (i : Fin 6) : (pair z (m i) (t i)).absNorm = m i := by
    have nz : NeZero (m i) := ⟨(by decide : ∀ j, m j ≠ 0) i⟩
    apply norm_pair z e he
    fin_cases i <;> decide +kernel
  let P (i : Fin 6) : (Ideal (𝓞 K))⁰ := ⟨_, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
    ((N i) ▸ (by decide : ∀ j, m j ≠ 0) i)⟩
  have cls (I : (Ideal (𝓞 K))⁰) {x : 𝓞 K} (h : I.val = span {x}) : ClassGroup.mk0 I = 1 :=
    (ClassGroup.mk0_eq_one_iff I.2).mpr ⟨x,h⟩
  have pr (i : Fin 6) : (P i).val.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    ((N i) ▸ (by decide : ∀ j, (m j).Prime) i)
  refine ⟨P,fun i => ⟨rfl,pr i,N i⟩,?_⟩
  obtain ⟨_,h10,h4,h3,h7,h17⟩ := relations z hz
  let g := ClassGroup.mk0 (P 1)
  have g10 : g^10 = 1 := (map_pow ClassGroup.mk0 _ _).symm.trans (cls (P 1^10) h10)
  have rel' (n : ℕ) (j : Fin 6) {x : 𝓞 K} (h : (P 1).val^n*(P j).val = span {x}) :
      g^n * ClassGroup.mk0 (P j) = 1 := by
    rw [← map_pow,← map_mul]; exact cls (P 1^n*P j) h
  have e4 := rel' 4 0 h4
  have e3 := rel' 3 3 h3
  have e7 := rel' 5 4 h7
  have e17 := rel' 5 5 h17
  have e5 : ClassGroup.mk0 (P 2)*ClassGroup.mk0 (P 3) = 1 := by
    rw [← map_mul]; exact cls (P 2*P 3) (conjugates z hz)
  have a2 : ClassGroup.mk0 (P 0) = g^6 := by
    apply mul_left_cancel (a:=g^4); rw [e4,← pow_add]; exact g10.symm
  have a7 (j) (hj : g^5 * ClassGroup.mk0 (P j)=1) : ClassGroup.mk0 (P j) = g^5 := by
    apply mul_left_cancel (a:=g^5); rw [hj,← pow_add]; exact g10.symm
  have a5 : ClassGroup.mk0 (P 2)=g^3 := mul_right_cancel (e5.trans e3.symm)
  have n2 := exclude z e he (I:=(P 0).val) (Or.inl (N 0))
  have n7 := exclude z e he (I:=(P 4).val) (Or.inr (N 4))
  have g6 : g^6 ≠ 1 := fun h => n2 ((ClassGroup.mk0_eq_one_iff (P 0).2).mp (a2.trans h))
  have g5 : g^5 ≠ 1 := fun h => n7 ((ClassGroup.mk0_eq_one_iff (P 4).2).mp ((a7 _ e7).trans h))
  have ho := orderOf_dvd_of_pow_eq_one g10
  have hs := Nat.le_of_dvd (by decide : 0 < 10) ho
  have hn6 : ¬ orderOf g ∣ 6 := fun h => g6 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hn5 : ¬ orderOf g ∣ 5 := fun h => g5 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hh : orderOf g = 10 := by
    revert ho hn6 hn5
    generalize orderOf g = n at hs ⊢
    interval_cases n <;> decide
  exact ⟨hh,a2,a5,a7 _ e7,a7 _ e17⟩

end TenQuadraticClasses

open TenQuadraticClasses in
/-- **The ten ideal classes of the quadratic field of discriminant −119.**
Assume a quadratic number field contains a square root δ of −119 and put ω=(1+δ)/2. Its class
group is cyclic of order ten, generated by the prime (3,ω). With this generator g, the classes of
(2,ω), (5,ω) and the ramified primes above 7 and 17 are g⁶, g³, g⁵ and g⁵. The fifth power of
(2,ω) is generated by ω−2, and the tenth power of (3,ω) by 87+40ω. Multiplying the third power
of (3,ω) by (5,ω−1) gives the principal ideal generated by 3+2ω. Multiplying its fifth power
by the primes above 7 and 17 gives generators 33+4ω and −39+10ω, respectively.

Source: Tom Weston, *Algebraic Number Theory*, [Chapter 4 §3.5, pp. 90–92](https://drive.google.com/file/d/1GxOODZ_D4NoOrEwdINpGNeUvF4BUwGlr/view#page=90).
The ramified-prime identifications and the principal generators refine the split-prime table. -/
public theorem ten_ideal_classes_of_the_quadratic_field_of_discriminant_minus_119
    {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2) {δ : K} (hd : δ ^ 2 = -119) :
    Nat.card (ClassGroup (𝓞 K)) = 10 ∧ ∃ z : 𝓞 K, (z : K) = (1+δ)/2 ∧
      ∃ P : Fin 6 → (Ideal (𝓞 K))⁰,
        (∀ i, (P i).val = span {((![2,3,5,5,7,17] : Fin 6 → ℤ) i : 𝓞 K),
          z + ((![0,0,0,-1,-4,-9] : Fin 6 → ℤ) i : 𝓞 K)} ∧ (P i).val.IsPrime ∧
          (P i).val.absNorm = (![2,3,5,5,7,17] : Fin 6 → ℕ) i) ∧
        let g := ClassGroup.mk0 (P 1)
        orderOf g = 10 ∧ ClassGroup.mk0 (P 0) = g^6 ∧ ClassGroup.mk0 (P 2) = g^3 ∧
        ClassGroup.mk0 (P 4) = g^5 ∧ ClassGroup.mk0 (P 5) = g^5 ∧
        (P 4).val^2 = span {(7 : 𝓞 K)} ∧ (P 5).val^2 = span {(17 : 𝓞 K)} ∧
        (P 0).val^5 = span {z-2} ∧ (P 1).val^10 = span {87+40*z} ∧
        (P 1).val^3*(P 3).val = span {3+2*z} ∧ (P 1).val^5*(P 4).val = span {33+4*z} ∧
        (P 1).val^5*(P 5).val = span {-39+10*z} := by
  let z := w hK hd
  have hz := rel hK hd
  obtain ⟨e,he⟩ := bij hK hd
  obtain ⟨P,hp,ho,h2,h5,h7,h17⟩ := class_data hz e he
  obtain ⟨r2,r3,_,r5,r7,r17⟩ := relations z hz
  refine ⟨card_class hK hd,z,rfl,P,?_,ho,h2,h5,h7,h17,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; obtain ⟨h,p,n⟩ := hp i
    refine ⟨?_,p,n⟩; rw [h]; fin_cases i <;> rfl
  · rw [(hp 4).1]
    change pair (w hK hd) 7 (-4) ^ 2 = span {7}
    simpa only [Int.cast_ofNat] using ram hz (p:=7) (r:=4) (u:=-1) (v:=-2) (h:=-6) (a:=1) (b:=1)
      (by decide) (by decide) (by decide) (by decide)
  · rw [(hp 5).1]
    change pair (w hK hd) 17 (-9) ^ 2 = span {17}
    simpa only [Int.cast_ofNat] using ram hz (p:=17) (r:=9) (u:=-1) (v:=3) (h:=-6) (a:=-1) (b:=-3)
      (by decide) (by decide) (by decide) (by decide)
  · rw [(hp 0).1]; simpa [value,sub_eq_add_neg,add_comm] using r2
  · rw [(hp 1).1]; simpa [value] using r3
  · rw [(hp 1).1,(hp 3).1]; simpa [value] using r5
  · rw [(hp 1).1,(hp 4).1]; simpa [value] using r7
  · rw [(hp 1).1,(hp 5).1]; simpa [value] using r17

end MetaMathlibExt
