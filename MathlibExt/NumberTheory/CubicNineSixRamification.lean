/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-!
# Ramification of two and three in the cubic field defined by X³ − 9X − 6

## References

* Keith Conrad, *Discriminants and ramified primes*, Example 1.2.
-/

namespace NumberField
open Polynomial
open scoped NumberField
private noncomputable abbrev S {A : Type*} [CommRing A] (x : A) := Ideal.span {x}

private lemma split6 {A : Type*} [CommRing A] (x b : A) (hb : x * b = 6) :
    let U : Ideal A := Ideal.span {2,x}; let V : Ideal A := Ideal.span {3,x}
    U*V=S x := by
  intro U V; rw [Ideal.span_pair_mul_span_pair]; apply le_antisymm
  · apply Ideal.span_le.mpr; rintro _ (rfl|rfl|rfl|rfl) <;> apply Ideal.mem_span_singleton.mpr
    · exact ⟨b,by rw [hb]; norm_num⟩
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    let J : Ideal A := Ideal.span {2*3,2*x,x*3,x*x}
    have a : 2*x ∈ J := Ideal.subset_span (by simp)
    have c : x*3 ∈ J := Ideal.subset_span (by simp)
    change x ∈ J
    exact (show x=x*3-2*x by ring) ▸ J.sub_mem c a

private lemma sameNorm {K : Type*} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}
    (le : I ≤ J) (h : Ideal.absNorm I = Ideal.absNorm J) (nz : Ideal.absNorm I ≠ 0) : I=J := by
  obtain ⟨D,hd⟩ := (Ideal.dvd_iff_le.mpr le)
  have jpos : 0<Ideal.absNorm J := by omega
  have n : Ideal.absNorm D=1 := by rw [hd,map_mul] at h; nlinarith only [h,jpos]
  rw [Ideal.absNorm_eq_one_iff.mp n] at hd; simpa using hd

/-- **The primes two and three ramify differently in the cubic defined by X³ − 9X − 6.**
Let $K$ be a number field generated over $\mathbb Q$ by an algebraic integer $\theta$ whose
minimal polynomial is $X^3-9X-6$. Then the ring of integers $\mathcal O_K$ has distinct prime
ideals $P$ and $Q$ of norm two and a prime ideal $R$ of norm three such that, writing $(x)$ for the
principal ideal of $x$, $(2)=PQ^2$, $(3)=R^3$, $(\theta)=PR$ and $(\theta-3)=(\theta+3)=QR$.
The last two identities tell the simple factor $P$ of $2$ apart from the double factor $Q$.

Source: Keith Conrad, [*Discriminants and ramified primes*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/disc.pdf), Example 1.2, p. 1. -/
public theorem cubic_nine_six_ramification_two_three {K : Type*} [Field K] [NumberField K]
    (b : PowerBasis ℚ K) (θ : 𝓞 K) (hθ : b.gen = θ)
    (hf : minpoly ℚ b.gen = X ^ 3 - C 9 * X - C 6) :
    ∃ P Q R : Ideal (𝓞 K), P.IsPrime ∧ Q.IsPrime ∧ R.IsPrime ∧ P ≠ Q ∧
      Ideal.absNorm P=2 ∧ Ideal.absNorm Q=2 ∧ Ideal.absNorm R=3 ∧
      Ideal.span {(2:𝓞 K)}=P*Q^2 ∧ Ideal.span {(3:𝓞 K)}=R^3 ∧
      Ideal.span {θ}=P*R ∧ Ideal.span {θ-3}=Q*R ∧ Ideal.span {θ+3}=Q*R := by
  classical
  have d : b.dim=3 := by rw [←b.natDegree_minpoly,hf]; compute_degree!
  have dk : Module.finrank ℤ (𝓞 K)=3 := by
    rw [RingOfIntegers.rank,Module.finrank_eq_card_basis b.basis,Fintype.card_fin]; exact d
  have val : θ^3-9*θ=6 := by
    apply Subtype.ext
    change (θ:K)^3-9*(θ:K)=6
    have H := minpoly.aeval ℚ b.gen; rw [hf] at H
    simp only [map_sub,map_mul,map_pow,aeval_X,aeval_C,sub_eq_zero] at H
    simpa only [hθ,map_ofNat] using H
  have nθ : Ideal.absNorm (S θ)=6 := by
    rw [S,Ideal.absNorm_span_singleton]
    have H := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
    rw [d,hf,hθ,←Algebra.coe_norm_int] at H
    have hn : Algebra.norm ℤ θ=6 := by
      exact_mod_cast (show (Algebra.norm ℤ θ:ℚ)=6 by norm_num at H; exact H)
    rw [hn]; decide
  let P : Ideal (𝓞 K) := Ideal.span {2,θ}; let Q : Ideal (𝓞 K) := Ideal.span {2,θ-3}
  let R : Ideal (𝓞 K) := Ideal.span {3,θ}
  have p2 : (2:𝓞 K) ∈ P := Ideal.subset_span (by simp)
  have q2 : (2:𝓞 K) ∈ Q := Ideal.subset_span (by simp)
  have r3 : (3:𝓞 K) ∈ R := Ideal.subset_span (by simp)
  have ep : P*R=S θ := split6 θ ((θ-3)*(θ+3)) (by linear_combination val)
  have r' : Ideal.span {3,θ-3}=R := by
    apply le_antisymm
    · apply Ideal.span_le.mpr; rintro _ (rfl|rfl)
      exacts [r3,R.sub_mem (Ideal.subset_span (by simp)) r3]
    · apply Ideal.span_le.mpr; intro x hx; rcases hx with hx|hx
      · rw [hx]; exact Ideal.subset_span (by simp)
      · have eqx : x=(θ-3)+3 := (Set.mem_singleton_iff.mp hx).trans (by ring)
        rw [eqx]; exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have eq : Q*R=S (θ-3) := r' ▸ split6 (θ-3) (θ*(θ+3)) (by linear_combination val)
  have ea : S (θ-3)=S (θ+3) := by
    apply le_antisymm <;> apply (Ideal.span_singleton_le_iff_mem _).mpr <;>
      apply Ideal.mem_span_singleton.mpr
    · exact ⟨1+3*θ-θ^2,by linear_combination val⟩
    · exact ⟨1+3*θ+θ^2,by linear_combination -val⟩
  have mult : P*Q^2*R^3=S (6:𝓞 K) := by
    calc
      P*Q^2*R^3 = (P*R)*(Q*R)*(Q*R) := by ring
      _ = S θ * S (θ-3) * S (θ+3) := congrArg₂ (· * ·) (congrArg₂ (· * ·) ep eq) (eq.trans ea)
      _ = S (θ*(θ-3)*(θ+3)) := by simp only [S,Ideal.span_singleton_mul_span_singleton]
      _ = _ := congrArg S (by linear_combination val)
  have n (k : ℕ) : Ideal.absNorm (S (k:𝓞 K))=k^3 := by
    rw [S,Ideal.absNorm_span_singleton,show (k:𝓞 K)=algebraMap ℤ _ (k:ℤ) by simp,
      Algebra.norm_algebraMap,dk,Int.natAbs_pow,Int.natAbs_natCast]
  have nd₂ (A : Ideal (𝓞 K)) (h : (2:𝓞 K) ∈ A) : Ideal.absNorm A ∣ 8 := by
    have H := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
    exact H.trans (show Ideal.absNorm (S (2:𝓞 K)) ∣ 8 by
      rw [show (2:𝓞 K)=(2:ℕ) by norm_num,n]; decide)
  have nr : Ideal.absNorm R ∣ 27 := by
    have H := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr r3)
    exact H.trans (show Ideal.absNorm (S (3:𝓞 K)) ∣ 27 by
      rw [show (3:𝓞 K)=(3:ℕ) by norm_num,n]; decide)
  have a := congrArg Ideal.absNorm ep; rw [map_mul,nθ] at a
  have c := congrArg Ideal.absNorm mult
  rw [map_mul,map_mul,map_pow,map_pow,show Ideal.absNorm (S (6:𝓞 K))=216 from n 6] at c
  have nums (P Q R : ℕ) (h : P ∣ 8) (i : Q ∣ 8) (j : R ∣ 27) (a : P*R=6)
      (c : P*Q^2*R^3=216) : P=2 ∧ Q=2 ∧ R=3 := by
    have bp := Nat.le_of_dvd (by decide : 0<8) h
    have bq := Nat.le_of_dvd (by decide : 0<8) i
    have br := Nat.le_of_dvd (by decide : 0<6) (Dvd.intro_left P a)
    have H : ∀ (x y : Fin 9) (z : Fin 7), (x:ℕ) ∣ 8 → (y:ℕ) ∣ 8 → (z:ℕ) ∣ 27 →
        x.val*z.val=6 → x.val*y.val^2*z.val^3=216 → x.val=2 ∧ y.val=2 ∧ z.val=3 := by decide +kernel
    exact H ⟨P,by omega⟩ ⟨Q,by omega⟩ ⟨R,by omega⟩ h i j a c
  obtain ⟨np,nq,nr₃⟩ := nums _ _ _ (nd₂ P p2) (nd₂ Q q2) nr a c
  have six : (6:𝓞 K) ∈ P*Q^2*R^3 := mult ▸ Ideal.subset_span rfl
  have tw : S (2:𝓞 K)=P*Q^2 := by
    apply sameNorm ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rw [map_mul,map_pow,np,nq]; exact n 2
    · rw [show Ideal.absNorm (S (2:𝓞 K))=8 from n 2]; decide
    · have e8 := Ideal.mul_mem_mul p2 (Ideal.pow_mem_pow q2 2)
      have e6 := Ideal.mul_le_left (I := P*Q^2) (J := R^3) six
      exact (show (2:𝓞 K)=2*2^2-6 by norm_num) ▸ (P*Q^2).sub_mem e8 e6
  have th : S (3:𝓞 K)=R^3 := by
    apply sameNorm ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rw [map_pow,nr₃]; exact n 3
    · rw [show Ideal.absNorm (S (3:𝓞 K))=27 from n 3]; decide
    · have e27 := Ideal.pow_mem_pow r3 3
      have e6 := Ideal.mul_le_right (I := P*Q^2) (J := R^3) six
      exact (show (3:𝓞 K)=3^3-4*6 by norm_num) ▸ (R^3).sub_mem e27 ((R^3).mul_mem_left 4 e6)
  have pr (I : Ideal (𝓞 K)) {m : ℕ} (h : Ideal.absNorm I=m) (hm : Nat.Prime m) :=
    Ideal.isPrime_of_irreducible_absNorm (I := I) (by
      rw [h]; exact (Nat.irreducible_iff_nat_prime _).mpr hm)
  refine ⟨P,Q,R,pr P np (by decide),pr Q nq (by decide),pr R nr₃ (by decide),
    ?_,np,nq,nr₃,tw,th,ep.symm,eq.symm,ea.symm.trans eq.symm⟩
  intro e; have hθ₀ : θ∈P := Ideal.subset_span (by simp)
  have hθ₁ : θ-3∈P := e ▸ (show θ-3 ∈ Q from Ideal.subset_span (by simp))
  have h₁ : (1:𝓞 K) ∈ P := (show (1:𝓞 K)=θ-(θ-3)-2 by ring) ▸ P.sub_mem (P.sub_mem hθ₀ hθ₁) p2
  rw [Ideal.eq_top_of_isUnit_mem P h₁ isUnit_one,Ideal.absNorm_top] at np; contradiction

end NumberField
