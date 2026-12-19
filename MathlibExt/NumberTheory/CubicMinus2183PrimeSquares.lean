/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The prime ideals over three in $\mathbb Z[\alpha]$ with $\alpha^3=\alpha+9$

## References

* Keith Conrad, *Class group calculations*, Example 3.5.
-/

open Polynomial
namespace AdjoinRoot
private noncomputable abbrev f : ℤ[X] := X^3-X-C 9
private noncomputable abbrev R := AdjoinRoot f
private noncomputable abbrev θ : R := root f
private noncomputable abbrev z (t : ℤ) := θ-(t : R)
private noncomputable abbrev P (t : ℤ) : Ideal R := Ideal.span {3,z t}
private lemma relation : θ^3-θ=9 := by
  have H := eval₂_root f; simpa [f,sub_eq_zero] using H
private lemma lin (t : ℤ) : z t ∈ P t := Ideal.subset_span (by simp)
private lemma three (t : ℤ) : (3:R) ∈ P t := Ideal.subset_span (by simp)
private lemma res (t : ℤ) : ∃ e : (R ⧸ P t) ≃+* ZMod 3, e (Ideal.Quotient.mk _ θ)=t := by
  let v : R →+* ZMod 3 := lift (Int.castRingHom _) (t:ZMod 3) (by
    suffices (9:ZMod 3)=0 by simpa [f,ZMod.pow_card] using neg_eq_zero.mpr this
    decide)
  have vt : v θ=t := lift_root ..
  have ker : P t=RingHom.ker v := by
    apply le_antisymm
    · apply Ideal.span_le.mpr; rintro _ (rfl|rfl)
      · change v (3:R)=0; rw [map_ofNat]; decide
      · simp [RingHom.mem_ker,z,vt]
    · intro w hw; obtain ⟨q,rfl⟩ := mk_surjective w
      have d := X_sub_C_dvd_sub_C_eval (p := q) (a := t)
      obtain ⟨b,hb⟩ := d
      have eqn := congrArg (mk f) hb
      have ct (n : ℤ) : mk f (C n)=(n:R) := by rw [mk_C]; exact map_intCast (of f) n
      rw [map_sub,ct,map_mul,map_sub,mk_X,ct] at eqn
      have vq : ((q.eval t:ℤ):ZMod 3)=0 := by
        have H := congrArg v eqn
        rw [map_sub,map_intCast,map_mul,map_sub,map_intCast,vt,sub_self,zero_mul] at H
        rw [RingHom.mem_ker.mp hw] at H; simpa using H
      obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp vq
      have e : mk f q = (θ-(t:R))*mk f b+((q.eval t : ℤ):R) := by linear_combination eqn
      rw [e,hc,Int.cast_mul,Int.cast_natCast];
      exact (P t).add_mem ((P t).mul_mem_right _ (lin t)) ((P t).mul_mem_right _ (three t))
  have sur : Function.Surjective v := by
    intro j; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective j; exact ⟨i,map_intCast ..⟩
  exact ⟨(Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective sur),vt⟩

private lemma squared (t : ℤ) (ht : t ^ 3 = t) : P t ^ 2=Ideal.span {z t} := by
  have a : (t:R)^3=t := by exact_mod_cast congrArg (Int.castRingHom R) ht
  have big : (9:R)=z t*(θ^2+(t:R)*θ+(t:R)^2-1) := by dsimp [z]; linear_combination a-relation
  have id : z t = z t*z t*(z t+3*(t:R)) + (3:R)*z t*(t:R)^2-9 := by
    dsimp [z]; linear_combination a-relation
  rw [sq, P,Ideal.span_pair_mul_span_pair]; apply le_antisymm
  · apply Ideal.span_le.mpr; rintro _ (rfl|rfl|rfl|rfl) <;> apply Ideal.mem_span_singleton.mpr
    · exact ⟨_,by norm_num; exact big⟩
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    let J : Ideal R := Ideal.span {3*3,3*z t,z t*3,z t*z t}
    have h₁ : z t*z t ∈ J := Ideal.subset_span (by simp)
    have h₂ : 3*z t ∈ J := Ideal.subset_span (by simp)
    have h₃ : (9:R) ∈ J := (show (9:R)=3*3 by norm_num) ▸ Ideal.subset_span (by simp)
    change z t ∈ J
    rw [id]
    exact J.sub_mem (J.add_mem (J.mul_mem_right _ h₁) (J.mul_mem_right _ h₂)) h₃

/-- **Three prime ideal squares over 3 in $\mathbb Z[\alpha]$, $\alpha^3=\alpha+9$.**
Let $\mathbb Z[\alpha]=\mathbb Z[X]/(X^3-X-9)$, with $\alpha$ the class of $X$.
For $t=0,1,-1$ the ideals $P_t=(3,\alpha-t)$ are prime, pairwise distinct, and each has a ring
isomorphism $\mathbb Z[\alpha]/P_t\cong\mathbb F_3$ sending $\alpha$ to $t$.
Their product is $(3)$, their respective squares are $(\alpha-t)$, and $P_{-1}=(\alpha-2)$.

Source: Keith Conrad, [*Class group calculations*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgpex.pdf), Example 3.5, pp. 6–7, especially (3.1). The ideal identities below use the monic presentation, not a new computation of the class number. -/
public theorem cubic_minus_2183_three_prime_squares :
    let f : ℤ[X] := X^3-X-C 9; let R := AdjoinRoot f; let α := root f
    let P (t : ℤ) : Ideal R := Ideal.span {3,α-(t:R)}
    (∀ t ∈ ({0,1,-1} : Set ℤ), (P t).IsPrime ∧
      (∃ e : (R ⧸ P t) ≃+* ZMod 3, e (Ideal.Quotient.mk _ α)=t) ∧
        P t^2=Ideal.span {α-(t:R)}) ∧
    Set.InjOn P {0,1,-1} ∧ P 0*P 1*P (-1)=Ideal.span {(3:R)} ∧ P (-1)=Ideal.span {α-2} := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro t ht; obtain ⟨e,he⟩ := res t
    refine ⟨(Ideal.Quotient.isDomain_iff_prime _).mp (e.injective.isDomain e.toRingHom),
      ⟨e,he⟩,squared t ?_⟩
    rcases ht with rfl|rfl|rfl <;> decide
  · intro t ht u hu eqn; obtain ⟨e,he⟩ := res u
    change P t=P u at eqn; have h : z t ∈ P u := eqn ▸ lin t
    have H := congrArg e (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    simp only [z,map_sub,map_intCast,he,map_zero] at H
    rcases ht with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;> revert H <;> decide
  · let J := P 0*P 1*P (-1)
    have prod : z 0*z 1*z (-1) = 9 := by dsimp [z]; push_cast; linear_combination relation
    apply le_antisymm
    · change (P 0*P 1)*P (-1) ≤ Ideal.span {(3:R)}
      unfold P; rw [Ideal.span_pair_mul_span_pair,Ideal.span_mul_span]; apply Ideal.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩; rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl <;>
        apply Ideal.mem_span_singleton.mpr <;> first
        | exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        | exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        | exact dvd_mul_left _ _
        | exact ⟨3,prod.trans (by norm_num)⟩
    · have m (a b c : R) (ha : a ∈ P 0) (hb : b ∈ P 1) (hc : c ∈ P (-1)) : a*b*c ∈ J :=
        Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc
      have one : (3:R) = 27 - 4*(3*z 0*z 1-2*(z 1*z (-1)*3)+z 0*z (-1)*3) := by
        dsimp [z]; push_cast; ring
      apply (Ideal.span_singleton_le_iff_mem _).mpr; change (3:R) ∈ J; rw [one]
      have h27 := m _ _ _ (three 0) (three 1) (three (-1))
      have h1 := m _ _ _ (lin 0) (lin 1) (three (-1))
      have h2 := m _ _ _ (three 0) (lin 1) (lin (-1))
      have h3 := m _ _ _ (lin 0) (three 1) (lin (-1))
      have H := J.sub_mem h27 (J.mul_mem_left 4
        (J.add_mem (J.sub_mem h1 (J.mul_mem_left 2 h2)) h3))
      convert H using 1; ring
  · have eqn : (3:R)=(θ-2)*(θ^2+2*θ+3) := by linear_combination -relation
    apply le_antisymm
    · apply Ideal.span_le.mpr; rintro _ (rfl|rfl) <;> apply Ideal.mem_span_singleton.mpr
      · exact ⟨_,eqn⟩
      · exact ⟨1+(θ^2+2*θ+3),by change θ-((-1:ℤ):R)=_; push_cast; linear_combination -relation⟩
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact (show θ-2=z (-1)-3 by dsimp [z]; push_cast; ring) ▸
        (P (-1)).sub_mem (lin (-1)) (three (-1))

end AdjoinRoot
