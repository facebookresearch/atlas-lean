/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two primes over twenty-three in the Selmer cubic order

Reduction at each of the two roots identifies the residue field. To get the exact ideal
product, use the cubic relation and integral linear combinations; factoring only the
residue polynomial would not by itself establish the ideal equality.

## References

* K. Kedlaya, UC San Diego Math 204A, fall 2022, problem set 2, problem 5, p. 1,
  <https://kskedlaya.org/math204a-fall22/ps2.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial AdjoinRoot

private noncomputable abbrev f : ℤ[X] := X^3-X-1
private abbrev R := AdjoinRoot f
private noncomputable abbrev α := root f
private abbrev F := ZMod 23
private instance spttInst1 : Fact (Nat.Prime 23) := ⟨by decide⟩
private noncomputable abbrev I (r : ℤ) := Ideal.span {(23 : R),α-(r:R)}
private noncomputable def red (r : ℤ) (h : (r : F) ^ 3 - r - 1 = 0) : R →+* F :=
  AdjoinRoot.lift (Int.castRingHom F) (r:F) (by simpa [f,eval₂_sub,eval₂_pow] using h)

private lemma kernel (r : ℤ) (h : (r : F) ^ 3 - r - 1 = 0) : I r = RingHom.ker (red r h) := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro z (rfl | rfl)
    · change red r h 23 = 0; rw [map_ofNat]; decide
    · change red r h _ = 0; rw [map_sub,map_intCast]; simp [red,AdjoinRoot.lift_root]
  · intro z hz; obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
    change red r h (mk f g) = 0 at hz
    have hr : ((g.eval r : ℤ) : F) = 0 := by simpa [red,AdjoinRoot.lift_mk,hom_eval₂] using hz
    obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hr
    have hx := sub_dvd_eval_sub α (r:R) (g.map (Int.castRingHom R))
    rw [eval_map,eval_map] at hx
    have Hα : g.eval₂ (Int.castRingHom R) α = mk f g := by
      rw [show Int.castRingHom R = algebraMap ℤ R from Subsingleton.elim ..,← aeval_def]
      exact AdjoinRoot.aeval_eq g
    rw [Hα] at hx
    have hv : g.eval₂ (Int.castRingHom R) (r:R) = ((g.eval r : ℤ) : R) := by
      simp
    rw [hv,hm] at hx
    obtain ⟨u,hu⟩ := hx
    have h1 : α-(r:R) ∈ I r := Ideal.subset_span (by simp)
    have h2 : (23:R) ∈ I r := Ideal.subset_span (by simp)
    have H : mk f g = (α-(r:R))*u + 23*(m:R) := by push_cast at hu; linear_combination hu
    rw [H]; exact (I r).add_mem ((I r).mul_mem_right _ h1) ((I r).mul_mem_right _ h2)

/-- **The ramified factorization of twenty-three in the Selmer cubic.**
In $R=\mathbb Z[X]/(X^3-X-1)$ let $\alpha$ be the class of $X$. The ideal $(23)$ equals
$P^2Q$, where $P=(23,\alpha-10)$ and $Q=(23,\alpha-3)$ are distinct prime ideals. Both
residue fields are isomorphic to $\mathbb F_{23}$.

Source: posed as an exercise in K. Kedlaya, Math 204A, fall 2022, problem set 2, problem 5, p. 1,
<https://kskedlaya.org/math204a-fall22/ps2.pdf>
(the factorization $(23)=P^2Q$ into the distinct prime ideals $P$ and $Q$).
The identification of both residue fields with $\mathbb F_{23}$ and the explicit proof are derived
here. -/
public theorem selmer_cubic_prime_twenty_three :
    let f := (X^3-X-1 : ℤ[X]); let S := AdjoinRoot f; let a := root f
    let P := Ideal.span {(23:S),a-10}; let Q := Ideal.span {(23:S),a-3}
    P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ Nonempty ((S ⧸ P) ≃+* ZMod 23) ∧
      Nonempty ((S ⧸ Q) ≃+* ZMod 23) ∧ Ideal.span {(23:S)} = P^2*Q := by
  let x := α-10; let y := α-3
  let P := I 10; let Q := I 3; let J := P^2*Q
  have hp := kernel 10 (by decide +kernel); have hq := kernel 3 (by decide +kernel)
  have p1 : x ∈ P := Ideal.subset_span (by simp [x])
  have p2 : (23:R) ∈ P := Ideal.subset_span (by simp)
  have q1 : y ∈ Q := Ideal.subset_span (by simp [y])
  have q2 : (23:R) ∈ Q := Ideal.subset_span (by simp)
  have equivQ (r : ℤ) (h : (r : F) ^ 3 - r - 1 = 0) : Nonempty ((R ⧸ I r) ≃+* F) :=
    ⟨(Ideal.quotEquivOfEq (kernel r h)).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (red r h)))⟩
  change P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ Nonempty ((R ⧸ P) ≃+* F) ∧ Nonempty ((R ⧸ Q) ≃+* F) ∧ _
  refine ⟨(by change (I 10).IsPrime; rw [hp]; exact RingHom.ker_isPrime _),
    (by change (I 3).IsPrime; rw [hq]; exact RingHom.ker_isPrime _),?_,
    equivQ 10 (by decide +kernel),equivQ 3 (by decide +kernel),?_⟩
  · intro H; have hmem := H ▸ p1; change x ∈ I 3 at hmem; rw [hq] at hmem
    change red 3 _ (α-10) = 0 at hmem; rw [map_sub,map_ofNat] at hmem
    have H3 : red 3 (by decide +kernel) α = (3:F) := AdjoinRoot.lift_root _
    rw [H3] at hmem; exact (by decide : (3:F)-10 ≠ 0) hmem
  have cub : α^3-α-1 = 0 := by simpa [f,eval₂_pow] using AdjoinRoot.eval₂_root f
  have rel : x^2*y = 23*(-x^2-13*x-43) := by dsimp [x,y]; linear_combination cub
  change Ideal.span {(23:R)} = J
  apply le_antisymm
  · apply J.span_singleton_le_iff_mem.mpr
    let q := Ideal.Quotient.mk J
    have kill (a b c : R) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ Q) : q (a*b*c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by
        dsimp only [J]; rw [sq]; exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc)
    have e0 := kill 23 23 23 p2 p2 q2
    have e2 := kill 23 x y p2 p1 q1; have e3 := kill x x 23 p1 p1 q2
    have e4 := kill x x y p1 p1 q1
    have e5 := kill 23 x 23 p2 p1 q2; have e6 := kill 23 23 y p2 p2 q1
    have hxy : q y = q x + 7 := by dsimp [x,y]; rw [map_sub,map_sub,map_ofNat,map_ofNat]; ring
    have ee := congrArg q rel
    simp only [map_mul,map_pow,map_sub,map_neg,map_ofNat] at e0 e2 e3 e4 e5 e6 ee
    rw [hxy] at e2 e4 e6 ee
    have H2 : (23 : R ⧸ J)^2 = 0 := by linear_combination 10*(e6-e5)-3*e0
    have Hx : 23*q x = 0 := by linear_combination 10*(e2-e3)-3*e5
    have H43 : (23*43 : R ⧸ J) = 0 := by linear_combination ee-e4-e3-13*Hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp; change q 23 = 0; rw [map_ofNat]
    linear_combination 15*H2-8*H43
  · let L := Ideal.span {(23:R)}
    let g := Ideal.Quotient.mk L
    have h23 : g 23 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have im (r : ℤ) : (I r).map g = Ideal.span {g (α-r)} := by
      simp [I,Ideal.map_span,h23]
    have he : (P^2*Q).map g = ⊥ := by
      rw [Ideal.map_mul,Ideal.map_pow,im,im,Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton]
      change Ideal.span {(g x)^2*g y} = ⊥
      rw [← map_pow,← map_mul,rel,map_mul,h23,zero_mul,Ideal.span_singleton_zero]
    intro z hz; apply Ideal.Quotient.eq_zero_iff_mem.mp
    have H : g z ∈ (P^2*Q).map g := Ideal.mem_map_of_mem g hz
    rw [he] at H; exact H

end MathlibExt.NumberTheory
