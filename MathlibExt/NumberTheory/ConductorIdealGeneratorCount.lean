/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.OrderOfConductor
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Generator count of the ideal in an order of integer conductor

## References

* Keith Conrad, *Ideal factorization*, Example 8.4.
-/

namespace NumberField
open Module

/-- **The ideal of the integer-conductor order needs as many generators as the field degree.**
For a number field of degree $n\ge3$ and an integer $c\ge2$, form $O=\mathbb Z+c\mathcal O_K$.
The $O$-ideal $c\mathcal O_K$ has $n$ generators, and any finite generating family for
it has at least $n$ members. The integer $c$ need not be prime. The proof does not use
$n\ge3$; the hypothesis is kept because the source states the example only for $n\ge3$.

Source: Keith Conrad, [*Ideal factorization*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/idealfactor.pdf), Example 8.4, pp. 22–23. -/
public theorem conductor_ideal_minimum_generator_count (K : Type*) [Field K] [NumberField K]
    (c : ℕ) (hc : 2 ≤ c) (_hn : 3 ≤ finrank ℚ K) :
    let O := orderOfConductor K c
    let B := integralClosure ℤ K
    let j : O →ₐ[ℤ] B := Subalgebra.inclusion (orderOfConductor_le_integralClosure (K := K) c)
    let I := (Ideal.span {(c : B)}).comap j.toRingHom
    (∃ t : Fin (finrank ℚ K) → O, Ideal.span (Set.range t)=I) ∧
      ∀ (r : ℕ) (t : Fin r → O), Ideal.span (Set.range t)=I → finrank ℚ K ≤ r := by
  classical
  intro O B j I
  let u (b : B) : O := ⟨(c:K)*b,0,b,b.2,by simp⟩
  have ju (b : B) : j (u b)=(c:B)*b := rfl
  have mem (b : B) : u b ∈ I := Ideal.mem_span_singleton.mpr ⟨b,rfl⟩
  have cover (x : O) (h : x ∈ I) : ∃ b, u b=x := by
    obtain ⟨b,h⟩ := Ideal.mem_span_singleton.mp (show j x ∈ Ideal.span {(c:B)} from h)
    exact ⟨b,Subtype.ext (congrArg (fun y : B => y.val) h.symm)⟩
  have hB := isOrder_integralClosure K
  let : Module.Free ℤ B := hB.moduleFree
  let : Module.Finite ℤ B := inferInstanceAs (Module.Finite ℤ (𝓞 K))
  have dim : finrank ℤ B=finrank ℚ K := hB.finrank_eq
  let b := (Module.finBasis ℤ B).reindex (finCongr dim)
  constructor
  · refine ⟨fun i => u (b i), le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i,rfl⟩; exact mem _
    · intro x hx; obtain ⟨y,rfl⟩ := cover x hx
      apply (Submodule.mem_span_range_iff_exists_fun O).mpr
      refine ⟨fun i => ((b.repr y i : ℤ):O),?_⟩
      apply Subtype.ext
      change O.val (∑ i, ((b.repr y i : ℤ):O)*u (b i))=(c:K)*B.val y
      have H := congrArg B.val (b.sum_repr y)
      simp only [Algebra.smul_def,map_sum,map_mul,algebraMap_int_eq] at H
      rw [←H,Finset.mul_sum,map_sum]; apply Finset.sum_congr rfl
      intro i _; rw [map_mul,map_intCast]
      change _*((c:K)*(b i : K))=(c:K)*(B.val ((b.repr y i : ℤ):B)*(b i : K))
      rw [map_intCast]; ring
  · intro r t eqn
    have ht (i) : t i ∈ I := eqn ▸ Ideal.subset_span (Set.mem_range_self i)
    choose d hd using fun i => cover (t i) (ht i)
    let J : Ideal B := Ideal.span {(c:B)}
    let π := Ideal.Quotient.mk J
    have cc : π (c:B)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    let ρ : ZMod c →+* (B ⧸ J) := (Ideal.Quotient.lift (Ideal.span {(c:ℤ)})
      (Int.castRingHom (B ⧸ J)) (by
        change Ideal.span {(c:ℤ)} ≤ RingHom.ker (Int.castRingHom (B ⧸ J))
        rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
        simpa only [Int.coe_castRingHom, Int.cast_natCast] using
          (map_natCast π c).symm.trans cc)).comp (Int.quotientSpanNatEquivZMod c).symm.toRingHom
    let ψ (m : Fin r → ZMod c) := ∑ i, ρ (m i) * π (d i)
    have sur : Function.Surjective ψ := by
      intro v; obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
      have inSpan : u y ∈ Ideal.span (Set.range t) := eqn ▸ mem y
      obtain ⟨a,H⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp inSpan
      choose m e he hh using fun i => (a i).2
      have H' := congrArg j H
      have H₁ : ∑ i, j (a i) * d i=y := by
        apply mul_left_cancel₀ (by exact_mod_cast (show c ≠ 0 by omega) : (c:B)≠0)
        rw [Finset.mul_sum]; simpa only [smul_eq_mul,map_sum,map_mul,←hd,ju,mul_left_comm] using H'
      refine ⟨fun i => m i,?_⟩
      have red (i) : π (j (a i)) = (m i : B ⧸ J) := by
        have aeq : j (a i)=(m i:B)+(c:B)*⟨e i,he i⟩ := Subtype.ext (hh i)
        rw [aeq,map_add,map_intCast,map_mul,cc,zero_mul,add_zero]
      change ∑ i, ρ ((m i:ℤ):ZMod c)*π (d i)=π y
      rw [←H₁,map_sum]; simp only [map_mul,map_intCast,red]
    let : NeZero c := ⟨by omega⟩
    have card := Nat.card_le_card_of_surjective ψ sur
    rw [hB.natCard_quotient_natCast (by omega : 0<c),Nat.card_fun,
      Nat.card_fin,Nat.card_zmod] at card
    exact (Nat.pow_le_pow_iff_right (by omega : 1<c)).mp card

end NumberField
