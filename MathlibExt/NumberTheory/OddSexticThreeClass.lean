/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic

namespace MetaMathlibExt
open Ideal NumberField Matrix
open scoped NumberField nonZeroDivisors Matrix Pointwise

private lemma cube {R : Type*} [CommRing R] (m z : R) (t : R) (ht : m ^ 2 = 4 * t + 1)
    (h : z ^ 2 = 2 * z - m ^ 3) : span ({m,z} : Set R) ^ 3 = span {z} := by
  let I : Ideal R := span {m,z}
  have hm : m ∈ I := subset_span (by simp)
  have hz : z ∈ I := subset_span (by simp)
  apply le_antisymm
  · rw [pow_succ,sq]; simp only [span_mul_span]; apply span_le.mpr
    rintro v ⟨p,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    apply mem_span_singleton.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb hc
    rcases ha with ha|ha <;> subst a <;> rcases hb with hb|hb <;> subst b <;>
      rcases hc with hc|hc <;> subst c
    all_goals first | exact ⟨2-z,by linear_combination h⟩ | exact ⟨m*m,by ring1⟩ |
      exact ⟨m*z,by ring1⟩ | exact ⟨z*z,by ring1⟩
  · apply (span_singleton_le_iff_mem _).mpr
    have a : m^3 ∈ I^3 := Ideal.pow_mem_pow hm 3
    have b : z^3 ∈ I^3 := Ideal.pow_mem_pow hz 3
    have c : m^2*z ∈ I^3 := Ideal.mul_mem_mul (Ideal.pow_mem_pow hm 2) hz
    have eq : 4*z = z^3+(z+2)*m^3 := by linear_combination -(z+2)*h
    have hz4 : 4*z ∈ I^3 := eq ▸ (I^3).add_mem b ((I^3).mul_mem_left _ a)
    have e : z = m^2*z-t*(4*z) := by linear_combination -z*ht
    have H := (I^3).sub_mem c ((I^3).mul_mem_left t hz4)
    change z ∈ I^3; exact (congrArg (fun x ↦ x ∈ I^3) e).mpr H

private lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (d : ℤ) (hd : 0 < d) (s : K) (hs : s ^ 2 = -(d : K)) (a b : ℚ) :
    Algebra.norm ℚ ((a : K) + b * s) = a ^ 2 + d * b ^ 2 := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),s] := by
    apply LinearIndependent.pair_iff.mpr; intro r t eq
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at eq
    have h : (r:K)^2+(d:K)*(t:K)^2=0 := by
      rw [show (r:K) = -(t:K)*s by linear_combination eq]; linear_combination (t:K)^2*hs
    have ht : r^2+(d:ℚ)*t^2=0 := by exact_mod_cast h
    have dp : (0:ℚ)<d := by exact_mod_cast hd
    constructor <;> by_contra! hn
    · nlinarith [sq_pos_of_ne_zero hn,mul_nonneg dp.le (sq_nonneg t)]
    · nlinarith [sq_nonneg r,mul_pos dp (sq_pos_of_ne_zero hn)]
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have he : ⇑e = ![(1:K),s] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,-(d:ℚ)*b;b,a]
  let z := (a:K)+b*s
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0+(M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · change ((a:K)+b*s)*1=(a:K)*1+(b:K)*s; ring
    · norm_num [eq_ratCast]; linear_combination (b:K)*hs
  have hm : Algebra.leftMulMatrix e z=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,hm,det_fin_two]; dsimp [M]; ring

private lemma quotient {R : Type*} [CommRing R] (m : ℕ) (hmpos : m ≠ 0) (w : R) (I : Ideal R)
    (hm : (m : R) ∈ I) (hz : 1 + w ∈ I) (hc : Nat.card (R ⧸ I) = m)
    (coord : ∀ r : R, ∃ a b : ℤ, r=a+b*w) : Nonempty ((R ⧸ I) ≃+* ZMod m) := by
  let Q := R ⧸ I; let f := Ideal.Quotient.mk I
  have zero : (m:Q)=0 := by rw [← map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  let g := ZMod.castHom (ringChar.dvd zero) Q
  have surj : Function.Surjective g := by
    intro y; obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a,b,rfl⟩ := coord r
    have H : f (1+w)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [map_add,map_one] at H
    refine ⟨((a-b:ℤ):ZMod m),?_⟩; change g _=f _
    rw [map_intCast,map_add,map_intCast,map_mul,map_intCast]; push_cast; linear_combination -(b:Q)*H
  have nm : NeZero m := ⟨hmpos⟩
  exact ⟨(RingEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).mpr
    ⟨surj,by rw [Nat.card_zmod,hc]⟩)).symm⟩

/-- **An ideal class of exact order three throughout the squarefree odd sextic family.**
For odd $u$, $m=3u^2$ and squarefree $d=m^3-1$, the ideal $(m,1+√{-d})$ has quotient ring $ℤ/mℤ$.
The case $u=1$ is taken as known.

Source: Franz Lemmermeyer, Bilkent *Algebraic Number Theory*, Fall 2006, Proposition 4.6,
p. 56, <http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf#page=56>. Class-number divisibility
is stated there; the uniform ideal, quotient ring and exact order witness are derived here. -/
public theorem odd_sextic_three_class {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (u : ℕ) (hu : Odd u) (m : ℕ) (hm : m = 3 * u ^ 2)
    (d : ℤ) (hd : d = (m : ℤ) ^ 3 - 1) (sf : Squarefree d) (s : K) (hs : s ^ 2 = -(d : K)) :
    ∃ w : 𝓞 K, (w : K) = s ∧ let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K),1 + w}
      Nonempty (((𝓞 K) ⧸ I) ≃+* ZMod m) ∧ I.absNorm=m ∧ I^3=Ideal.span {1+w} ∧
      ¬ I.IsPrincipal ∧ (∃ hI : I ∈ (Ideal (𝓞 K))⁰, orderOf (ClassGroup.mk0 ⟨I,hI⟩) = 3) ∧
      3 ∣ classNumber K := by
  have up : 0<u := hu.pos
  have mp : 3≤m := by rw [hm]; nlinarith [Nat.one_le_pow 2 u up]
  have hmpos : 0<(m:ℤ) := by omega
  have dp : (m:ℤ)<d := by
    have e : (3:ℤ) ≤ m := by exact_mod_cast mp
    rw [hd]; nlinarith [mul_nonneg (show (0:ℤ) ≤ m-2 by omega) (sq_nonneg (m:ℤ)),
      mul_self_le_mul_self (by norm_num : (0:ℤ) ≤ 3) e]
  have dpos : 0<d := by omega
  obtain ⟨k,hk⟩ := hu
  have hm2 : (m:ℤ)%4=3 := by rw [hm,hk]; push_cast; ring_nf; omega
  have hd2 : (-d)%4=2 := by
    have E : (m:ℤ) ≡ 3 [ZMOD 4] := hm2
    exact (show -(d:ℤ) ≡ 2 [ZMOD 4] by rw [hd]; calc
      _ ≡ -(3^3-1) [ZMOD 4] := ((E.pow 3).sub (Int.ModEq.refl 1)).neg
      _ ≡ 2 [ZMOD 4] := by decide)
  have coord (x : K) : x∈integralClosure ℤ K ↔ ∃ a b : ℤ, x=a+b*s := by
    simpa [hd2] using mem_integralClosure_iff_of_sq_eq hK (m := -d) (by simpa using hs)
      (Int.squarefree_natAbs.mp (by simpa using (Int.squarefree_natAbs.mpr sf))) (by omega) x
  let w : 𝓞 K := ⟨s,(coord s).mpr ⟨0,1,by simp⟩⟩
  let z := 1+w; let I : Ideal (𝓞 K) := span {(m:𝓞 K),z}
  have eq : z^2=2*z-(m:𝓞 K)^3 := by
    apply RingOfIntegers.ext; change (1+s)^2=2*(1+s)-(m:K)^3
    have hh := congrArg (Int.cast : ℤ → K) hd; push_cast at hh; linear_combination hs-hh
  have hm4 : (4:ℤ) ∣ (m:ℤ)^2-1 := by
    have E : (m:ℤ) ≡ 3 [ZMOD 4] := hm2
    apply Int.dvd_of_emod_eq_zero
    exact ((E.pow 2).sub (Int.ModEq.refl 1)).trans (by decide : (3:ℤ)^2-1 ≡ 0 [ZMOD 4])
  obtain ⟨j,hj⟩ := hm4
  have hc : I^3=span {z} := cube _ _ (j:𝓞 K) (by exact_mod_cast (show (m:ℤ)^2=4*j+1 by omega)) eq
  have norm (x : 𝓞 K) (a b : ℤ) (h : (x:K)=a+b*s) : Algebra.norm ℤ x=a^2+d*b^2 := by
    apply Int.cast_injective (α := ℚ); rw [Algebra.coe_norm_int,h]; push_cast
    simpa only [Rat.cast_intCast] using coord_norm hK d dpos s hs (a:ℚ) (b:ℚ)
  have nz : Algebra.norm ℤ z=(m:ℤ)^3 := by
    rw [norm z 1 1 (by change 1+s=(_ : K)+_*s; norm_num)]; linarith
  have sz : I.absNorm=m := by
    apply Nat.pow_left_injective (by decide : 3≠0)
    change I.absNorm^3=m^3
    rw [← map_pow,hc,Ideal.absNorm_span_singleton,nz]
    simp
  have np : ¬I.IsPrincipal := by
    rintro ⟨x,hx⟩; change I=span {x} at hx
    obtain ⟨a,b,h⟩ := (coord _).mp x.property
    have val := sz; rw [hx,Ideal.absNorm_span_singleton,norm _ _ _ h,Int.natAbs_eq_iff] at val
    have b0 : b=0 := by
      by_contra hh; have hb := sq_pos_of_ne_zero hh
      rcases val with e|e <;> nlinarith [sq_nonneg a,mul_nonneg dpos.le (show 0≤b^2-1 by omega)]
    subst b
    have am : a^2 = (m:ℤ) := by
      simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at val
      rcases val with h|h
      · exact h
      · nlinarith [sq_nonneg a]
    have a2 : a^2=(3:ℤ)*u^2 := by rw [am,hm]; push_cast; rfl
    apply Nat.prime_three.not_isSquare
    apply Rat.isSquare_natCast_iff.mp; refine ⟨(a:ℚ)/u,?_⟩
    have ur : (u:ℚ)≠0 := by exact_mod_cast up.ne'
    field_simp; exact_mod_cast a2.symm
  have mem : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero fun h ↦ np (h ▸ bot_isPrincipal)
  let c := ClassGroup.mk0 ⟨I,mem⟩
  have three : c^3=1 := by
    change (ClassGroup.mk0 ⟨I,mem⟩)^3=1
    rw [← map_pow,SubmonoidClass.mk_pow,ClassGroup.mk0_eq_one_iff]; exact ⟨z,hc⟩
  have ord : orderOf c=3 :=
    orderOf_eq_prime three (fun h ↦ np ((ClassGroup.mk0_eq_one_iff mem).mp h))
  refine ⟨w,rfl,quotient m (by omega) w I (subset_span (by simp)) (subset_span (by simp [z])) ?_ ?_,
    sz,hc,np,⟨mem,ord⟩,ord ▸ orderOf_dvd_card⟩
  · simpa only [← Submodule.cardQuot_apply,← Ideal.absNorm_apply] using sz
  · intro x; obtain ⟨a,b,h⟩ := (coord _).mp x.property; exact ⟨a,b,RingOfIntegers.ext h⟩

end MetaMathlibExt
