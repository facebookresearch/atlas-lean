/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-!
# Finite conductors of complex characters modulo a prime square

## References

* J. S. Milne, *Class Field Theory*, version 4.03, Chapter V, Exercise 3.31.
-/

namespace DirichletCharacter
open Finset

private abbrev D (n : ℕ) := DirichletCharacter ℂ n

/-- **Distribution and product of the finite conductors modulo a prime square.**
For an odd prime $p$, consider all complex Dirichlet characters modulo $p^2$. Their finite
conductors take only the values $1,p,p^2$, with respective multiplicities $1,p-2,(p-1)^2$.
The product of the finite conductors, over all characters including the trivial one, is
$p^{p(2p-3)}$.

Source: posed as an exercise in J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter V, Example 3.30 and Exercise 3.31, p. 165. This computes the character side of the exercise for the finite conductor, without using the conductor–discriminant theorem. -/
public theorem prime_square_dirichlet_conductor_counts (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    let chars := Finset.univ (α := DirichletCharacter ℂ (p ^ 2))
    (chars.filter (fun χ => χ.conductor = 1)).card = 1 ∧
    (chars.filter (fun χ => χ.conductor = p)).card = p - 2 ∧
    (chars.filter (fun χ => χ.conductor = p ^ 2)).card = (p - 1) ^ 2 ∧
    ∏ χ ∈ chars, χ.conductor = p ^ (p * (2*p-3)) := by
  classical
  let hp : Nat.Prime p := Fact.out
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have not1 : p ≠ 1 := by omega
  have pbig : p < p^2 := by nlinarith
  let T := univ (α := D (p^2))
  let A := T.filter (fun χ => χ.conductor=1)
  let B := T.filter (fun χ => χ.conductor=p)
  let C := T.filter (fun χ => χ.conductor=p^2)
  let U := A ∪ B
  have hdiv : p ∣ p^2 := dvd_pow_self p (by decide)
  have allC (χ : D (p^2)) : χ.conductor=1 ∨ χ.conductor=p ∨ χ.conductor=p^2 := by
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
    interval_cases k <;> simp_all
  have aeq : A = {1} := by ext χ; simp [A,T,←eq_one_iff_conductor_eq_one]
  have ac : A.card = 1 := by rw [aeq]; simp
  have du : Disjoint A B := by simp [Finset.disjoint_left,A,B,T]; grind
  have dc : Disjoint U C := by simp [Finset.disjoint_left,U,A,B,C,T]; grind
  have hc : U ∪ C = T := by ext χ; simpa [U,A,B,C,T] using allC χ
  have umap : U = univ.image (changeLevel (R := ℂ) hdiv) := by
    ext χ
    simp only [U,A,B,T,mem_union,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      have hd : χ.conductor ∣ p := by rcases h with h|h <;> simp [h]
      have hf := (χ.mem_conductorSet_iff_conductor_dvd hdiv).mpr hd
      exact ⟨hf.χ₀,hf.eq_changeLevel.symm⟩
    · rintro ⟨ψ,rfl⟩; rw [conductor_changeLevel]
      exact (Nat.dvd_prime hp).mp ψ.conductor_dvd_level
  have uc : U.card = p-1 := by
    rw [umap,card_image_of_injective _ (changeLevel_injective hdiv),card_univ,
      ← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,Nat.totient_prime hp]
  have tc : T.card = p*(p-1) := by
    change Fintype.card (D (p^2)) = _
    rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_prime_pow_succ hp 1,pow_one]
  have bc : B.card = p-2 := by rw [show U=A ∪ B from rfl,card_union_of_disjoint du,ac] at uc; omega
  have cc : C.card = (p-1)^2 := by
    have h := congrArg card hc; rw [card_union_of_disjoint dc,uc,tc] at h
    have hs : p-1+1=p := by omega
    nlinarith only [h,congrArg (·*(p-1)) hs]
  refine ⟨ac,bc,cc,?_⟩
  change ∏ χ ∈ T, χ.conductor = _
  rw [←hc,prod_union dc,show U=A ∪ B from rfl,prod_union du]
  have prod' (n : ℕ) : ∏ χ ∈ T.filter (fun ψ => ψ.conductor=n), χ.conductor =
      n^(T.filter (fun ψ => ψ.conductor=n)).card := by
    rw [←prod_const]; apply prod_congr rfl; intro χ hχ; exact (mem_filter.mp hχ).2
  rw [prod' 1,prod' p,prod' (p^2),one_pow,one_mul,←pow_mul,←pow_add]
  change p^(B.card+2*C.card)=_; rw [bc,cc]; congr 1
  have u : p-2+2=p := by omega
  have v : p-1+1=p := by omega
  have w : 2*p-3+3=2*p := by omega
  nlinarith [congrArg (p*·) w,congrArg (·*(p-1)) v,congrArg (p*·) v]

end DirichletCharacter
