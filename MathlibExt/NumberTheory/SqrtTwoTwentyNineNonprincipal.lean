/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.LinearCombination

/-!
# The two nonprincipal primes over three in the field of discriminant 229

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Homework 3 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw03a.pdf),
  Fall 2005, problem 4, pp. 2–3.
-/

set_option maxRecDepth 4000

namespace MetaMathlibExt
open scoped NumberField
open Ideal NumberField
private abbrev T := QuadraticAlgebra ℤ 57 1
private abbrev pair {R : Type*} [CommRing R] (w : R) := Ideal.span ({3,w} : Set R)
private def q (a b : ℤ) := a^2+a*b-57*b^2
private lemma no_norm (a b : ℤ) : q a b ≠ 3 ∧ q a b ≠ -3 := by
  suffices H : ∀ n : ℕ, ∀ a b : ℤ, b.natAbs=n → (q a b=3 ∨ q a b= -3) → False by
    exact ⟨fun h ↦ H _ a b rfl (Or.inl h), fun h ↦ H _ a b rfl (Or.inr h)⟩
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn h
    by_cases hb : b=0
    · subst b; have hh : a^2=3 ∨ a^2= -3 := by simpa [q] using h
      rcases hh with h|h
      · have H := congrArg (fun x : ℤ ↦ (x:ZMod 4)) h
        push_cast at H; exact (show ∀ v : ZMod 4, v^2 ≠ 3 by decide) a H
      · nlinarith [sq_nonneg a]
    have bb : 1≤|b| := by have := abs_pos.mpr hb; omega
    have hs : (2*a+b)^2=229*b^2+4*q a b := by dsimp [q]; ring
    have hL : (13*|b|)^2 < |2*a+b|^2 := by
      rw [sq_abs,mul_pow,sq_abs]; rcases h with h|h <;> rw [h] at hs <;>
        nlinarith [sq_pos_of_ne_zero hb]
    have hU : |2*a+b|^2 < (17*|b|)^2 := by
      rw [sq_abs,mul_pow,sq_abs]; rcases h with h|h <;> rw [h] at hs <;>
        nlinarith [sq_pos_of_ne_zero hb]
    have h₁ := (sq_lt_sq₀ (by positivity : 0≤13*|b|) (abs_nonneg _)).mp hL
    have h₂ := (sq_lt_sq₀ (abs_nonneg _) (by positivity : 0≤17*|b|)).mp hU
    have hh : |a-7*b| < |b| ∨ |a+8*b| < |b| := by
      simp only [abs_lt]; rw [abs_lt] at h₂; rw [lt_abs] at h₁
      rcases le_total 0 b with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h] at * <;> omega
    have step (u v : ℤ) (hv : |v| < |b|) (he : q u v= -q a b) : False := by
      have hh : v.natAbs<b.natAbs := by exact_mod_cast (show (v.natAbs:ℤ)<(b.natAbs:ℤ) by
        simpa only [Int.natCast_natAbs] using hv)
      apply ih _ (hn ▸ hh) u v rfl; omega
    rcases hh with hl|hl
    · exact step (57*b-8*a) (a-7*b) hl (by dsimp [q]; ring)
    · exact step (7*a+57*b) (a+8*b) hl (by dsimp [q]; ring)

private lemma residue {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (hθ : θ ^ 2 = 229) (w : 𝓞 K) (hw : (w : K) = (1 + θ) / 2) (hr : w ^ 2 = w + 57) :
    (pair w).IsPrime ∧ ¬ (pair w).IsPrincipal := by
  have sf : Squarefree (229:ℤ) := (Int.prime_ofNat_iff.mpr (by decide : Nat.Prime 229)).squarefree
  let L : T →ₐ[ℤ] 𝓞 K := QuadraticAlgebra.lift ⟨w,by simpa [sq,add_comm] using hr⟩
  have hL (a b : ℤ) : L ⟨a,b⟩=a+b*w := by simp [L,QuadraticAlgebra.lift_apply_apply,zsmul_eq_mul]
  have sur : Function.Surjective L := by
    intro x; obtain ⟨a,b,hab⟩ := (mem_integralClosure_iff_of_sq_eq hK (m := 229)
      (by simpa using hθ) sf (by decide) x.val).mp x.property
    refine ⟨⟨a,b⟩,?_⟩; rw [hL]; apply Subtype.ext
    change (a:K)+b*(w:K)=x.val
    simpa [hw] using hab.symm
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; rintro ⟨a,b⟩ h; rw [hL] at h
    have h' := congrArg (algebraMap (𝓞 K) K) h
    change (a:K)+b*(w:K)=0 at h'; rw [hw] at h'
    by_cases hb : b=0
    · subst b; have ha : a=0 := by simpa using h'
      subst a; rfl
    · exfalso; have hb₀ : (b:K) ≠ 0 := by exact_mod_cast hb
      have he : θ=((((-2*a-b:ℤ):ℚ)/b:ℚ):K) := by
        push_cast; apply (eq_div_iff hb₀).2; linear_combination 2*h'
      have hh : (((-2*a-b:ℤ):ℚ)/b)^2=229 := by
        apply Rat.cast_injective (α := K); push_cast at he ⊢; rw [← he]; exact hθ
      have H : IsSquare (229:ℤ) := Rat.isSquare_intCast_iff.mp (show IsSquare ((229:ℤ):ℚ) from
        ⟨_,by simpa [sq] using hh.symm⟩)
      exact (by norm_num : ¬IsSquare (229:ℤ)) H
  let e := RingEquiv.ofBijective L.toRingHom ⟨inj,sur⟩
  let f : T →ₐ[ℤ] ZMod 3 := QuadraticAlgebra.lift ⟨0,by decide +kernel⟩
  let φ := f.toRingHom.comp e.symm.toRingHom
  have heφ (a b : ℤ) : φ (L ⟨a,b⟩)=a := by
    change f (e.symm (e ⟨a,b⟩))=a; simp [f,QuadraticAlgebra.lift_apply_apply,zsmul_eq_mul]
  have hφ : φ w=0 := by simpa [hL] using heφ 0 1
  have hker : pair w=RingHom.ker φ := by
    apply le_antisymm
    · apply span_le.mpr; intro x hx; rcases hx with rfl|hx
      · change φ 3=0; rw [map_ofNat]; decide
      · exact Set.mem_singleton_iff.mp hx ▸ hφ
    · intro x hx; obtain ⟨⟨a,b⟩,rfl⟩ := sur x; rw [RingHom.mem_ker,heφ] at hx
      obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hx
      rw [hL,hn]; push_cast
      exact (pair w).add_mem ((pair w).mul_mem_right _ (subset_span (by simp)))
        ((pair w).mul_mem_left _ (subset_span (by simp)))
  have hp : (pair w).IsPrime := hker ▸ RingHom.ker_isPrime φ
  refine ⟨hp,?_⟩; rintro ⟨g,hg⟩
  obtain ⟨z,rfl⟩ := sur g
  have hthree : (3:𝓞 K) ∈ pair w := subset_span (by simp)
  have hwmem : w ∈ pair w := subset_span (by simp)
  rw [hg,mem_span_singleton] at hthree hwmem
  obtain ⟨v,hv⟩ := hthree; obtain ⟨v,rfl⟩ := sur v
  obtain ⟨y,hy⟩ := hwmem; obtain ⟨y,rfl⟩ := sur y
  have h3 : (3:T)=z*v := inj (by rw [map_ofNat,map_mul]; exact hv)
  have hω : (⟨0,1⟩:T)=z*y := inj (by
    rw [map_mul,hL]; simpa only [Int.cast_zero,Int.cast_one,one_mul,zero_add] using hy)
  let N := QuadraticAlgebra.norm z
  have h₁ : N ∣ 9 := ⟨_, (congrArg QuadraticAlgebra.norm h3).trans (map_mul ..)⟩
  have h₂ : N ∣ -57 := ⟨_, (congrArg QuadraticAlgebra.norm hω).trans (map_mul ..)⟩
  have hd : N∣3 := by convert dvd_neg.mpr (dvd_add h₂ (h₁.mul_left 6)) using 1; norm_num
  have hh : N.natAbs∣3 := Int.natAbs_dvd_natAbs.mpr hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hh with h|h
  · apply hp.ne_top; rw [hg,span_singleton_eq_top]
    apply IsUnit.map L; apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    change IsUnit N; rcases Int.natAbs_eq_iff.mp h with h|h <;> simp [h]
  · have hq : N=q z.re z.im := by dsimp [N,q,QuadraticAlgebra.norm_def]; ring
    rcases Int.natAbs_eq_iff.mp h with h|h <;> have := no_norm z.re z.im <;> omega

/-- **The two primes over three in the real quadratic field of discriminant 229 are nonprincipal.**
In the quadratic number field $K=\mathbb Q(\sqrt{229})$, put $w=(1+\sqrt{229})/2$. In the
ring of integers, the ideals $(3,w)$ and $(3,1-w)$ are distinct prime ideals. Neither ideal
is generated by a single algebraic integer.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Homework 3 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw03a.pdf),
problem 4, pp. 2–3, identifies these two primes and rules out principality for both. -/
public theorem sqrt_229_primes_above_three_nonprincipal {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (θ : K) (hθ : θ ^ 2 = 229) :
    ∃ w : 𝓞 K, (w:K)=(1+θ)/2 ∧ let P := span ({3,w} : Set (𝓞 K))
      let Q := span ({3,1-w} : Set (𝓞 K))
      P.IsPrime ∧ Q.IsPrime ∧ P≠Q ∧ ¬P.IsPrincipal ∧ ¬Q.IsPrincipal := by
  have sf : Squarefree (229:ℤ) := (Int.prime_ofNat_iff.mpr (by decide : Nat.Prime 229)).squarefree
  let w : 𝓞 K := ⟨(1+θ)/2,(mem_integralClosure_iff_of_sq_eq hK (m := 229) (by simpa using hθ)
    sf (by decide) _).mpr ⟨0,1,by norm_num⟩⟩
  have hw : w^2=w+57 := by
    apply Subtype.ext; change ((1+θ)/2)^2=(1+θ)/2+57; linear_combination hθ/4
  have hq : (1-w)^2=1-w+57 := by linear_combination hw
  obtain ⟨hp,hp'⟩ := residue hK θ hθ w rfl hw
  obtain ⟨hq',hn⟩ := residue hK (-θ) (by simpa using hθ) (1-w) (by change 1-(1+θ)/2=_; ring) hq
  refine ⟨w,rfl,hp,hq',?_,hp',hn⟩
  intro he; apply hp.ne_top; apply (eq_top_iff_one _).mpr
  change pair w = pair (1-w) at he
  have hmem : 1-w ∈ pair w := by rw [he]; exact subset_span (by simp)
  simpa using (pair w).add_mem hmem (subset_span (by simp) : w ∈ pair w)

end MetaMathlibExt
