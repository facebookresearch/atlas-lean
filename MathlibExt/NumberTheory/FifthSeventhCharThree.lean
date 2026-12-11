/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Fifth and seventh roots of unity in characteristic three

## References

* Keith Conrad, *Cyclotomic extensions*, Example 3.3.
-/

open Polynomial
open scoped IntermediateField
namespace IntermediateField

private lemma degC {E : Type*} [Field E] [Algebra (ZMod 3) E] {x : E} {n : ℕ}
    (hn : Nat.Coprime 3 n) (h : IsPrimitiveRoot x n) (pos : 0 < n) [NeZero (n : E)] :
    Module.finrank (ZMod 3) (ZMod 3)⟮x⟯=orderOf (ZMod.unitOfCoprime 3 hn) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have H : aeval x (cyclotomic n (ZMod 3))=0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]; exact h.isRoot_cyclotomic pos
  have i : IsIntegral (ZMod 3) x := ⟨_,cyclotomic.monic n _,H⟩
  rw [adjoin.finrank i]; simpa using natDegree_of_dvd_cyclotomic_of_irreducible
    (f := 1) (by simp : Fintype.card (ZMod 3)=3^1) hn (minpoly.dvd _ _ H) (minpoly.irreducible i)

private lemma exact_order {G : Type*} [Monoid G] (u : G) (n : ℕ) (hn : 0 < n) (e : u ^ n = 1)
    (h : ∀ i : Fin n, 0 < i.val → u^i.val≠1) : orderOf u=n := by
  have pos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e⟩).orderOf_pos
  have le := Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one e)
  exact le_antisymm le (le_of_not_gt fun lt => h ⟨_,lt⟩ pos (pow_orderOf_eq_one u))

private lemma fixed {E : Type*} [Field E] [Algebra (ZMod 3) E]
    (A : IntermediateField (ZMod 3) E) [Finite A] (x : E) : x ∈ A ↔ x^Nat.card A=x := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let q := Fintype.card A
  rw [Nat.card_eq_fintype_card]
  have eqn : ∀ z : A, (z:E)^q=z := fun z => by exact_mod_cast FiniteField.pow_card z
  constructor
  · intro h; exact eqn ⟨x,h⟩
  · intro hx
    let f : E[X] := X^q-X
    have nz : f≠0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
    have le : Finset.univ.image (fun z : A => (z:E)) ⊆ f.roots.toFinset := by
      intro r hr; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hr
      rw [Multiset.mem_toFinset,mem_roots nz]; simp [f,IsRoot.def,eqn]
    have e : Finset.univ.image (fun z : A => (z:E))=f.roots.toFinset := by
      apply Finset.eq_of_subset_of_card_le le
      rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ]
      exact f.roots.toFinset_card_le.trans (f.card_roots'.trans (by
        dsimp [f]; rw [natDegree_X_pow_sub_X Fintype.one_lt_card]))
    have mem : x ∈ f.roots.toFinset := by
      rw [Multiset.mem_toFinset,mem_roots nz]; simpa [f,IsRoot.def] using sub_eq_zero.mpr hx
    rw [←e] at mem; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp mem; exact z.2

open Classical in
/-- **The fifth and seventh cyclotomic fields intersect in nine elements in characteristic three.**
In a common algebraic closure of $\mathbb F_3$, the two cyclotomic fields of degrees
four and six have intersection $\{z:z^9=z\}$, of degree two. Their compositum has
degree twelve. Thus coprime conductors need not give trivial intersection here.

Source: Keith Conrad, [*Cyclotomic extensions*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf), Theorem 2.8 and Example 3.3, pp. 5–6. The compositum degree is derived here. -/
public theorem char_three_fifth_seventh_cyclotomic_intersection
    (x y : AlgebraicClosure (ZMod 3)) (hx : IsPrimitiveRoot x 5) (hy : IsPrimitiveRoot y 7) :
    let A := (ZMod 3)⟮x⟯; let B := (ZMod 3)⟮y⟯
    Module.finrank (ZMod 3) A=4 ∧ Module.finrank (ZMod 3) B=6 ∧
      (∀ z, z ∈ A ⊓ B ↔ z^9=z) ∧ Module.finrank (ZMod 3) ↥(A ⊓ B)=2 ∧
      Module.finrank (ZMod 3) ↥(A ⊔ B)=12 := by
  classical
  intro A B
  let F := ZMod 3; let E := AlgebraicClosure F
  let ne (n : ℕ) (h : ¬3 ∣ n) : NeZero (n : E) := ⟨fun e => h ((CharP.cast_eq_zero_iff E 3 n).mp e)⟩
  let : NeZero (5:E) := ne 5 (by decide); let : NeZero (7:E) := ne 7 (by decide)
  let : NeZero (35:E) := ne 35 (by decide)
  have da : Module.finrank F A=4 :=
    (degC (by decide) hx (by decide)).trans
      (exact_order _ _ (by decide) (by decide +kernel) (by decide +kernel))
  have db : Module.finrank F B=6 :=
    (degC (by decide) hy (by decide)).trans
      (exact_order _ _ (by decide) (by decide +kernel) (by decide +kernel))
  let : FiniteDimensional F A := Module.finite_of_finrank_pos (by omega)
  let : FiniteDimensional F B := Module.finite_of_finrank_pos (by omega)
  let : Finite A := Module.finite_of_finite F; let : Finite B := Module.finite_of_finite F
  have ca : Nat.card A=81 := by rw [←FiniteField.pow_finrank_eq_natCard 3,da]; decide
  have cb : Nat.card B=729 := by rw [←FiniteField.pow_finrank_eq_natCard 3,db]; decide
  have eqn (z : E) : z ∈ A ⊓ B ↔ z^9=z := by
    change z ∈ A ∧ z ∈ B ↔ _; rw [fixed A,fixed B,ca,cb]
    by_cases zn : z=0; · simp [zn]
    have eqpow (n : ℕ) : z^(n+1)=z ↔ orderOf z ∣ n := by
      rw [pow_succ, mul_eq_right₀ zn, orderOf_dvd_iff_pow_eq_one]
    change (z^(80+1)=z ∧ z^(728+1)=z) ↔ z^(8+1)=z
    rw [eqpow,eqpow,eqpow,←Nat.dvd_gcd_iff,show Nat.gcd 80 728=8 by decide]
  have card : Nat.card ↥(A ⊓ B)=9 := by
    let ff : E[X] := X^9-X
    have sp := IsAlgClosed.splits ff
    have sep : ff.Separable := galois_poly_separable 3 9 (by decide)
    have nd : ff.natDegree=9 := natDegree_X_pow_sub_X (by decide)
    have H := card_rootSet_eq_natDegree (K := E) sep (by simpa using sp)
    let eqv : ↥(A ⊓ B) ≃ ff.rootSet E := Equiv.subtypeEquivRight fun z => by
      rw [eqn,mem_rootSet_of_ne (X_pow_sub_X_ne_zero (by decide : 1<9))]; simp [sub_eq_zero]
    rw [Nat.card_congr eqv,Nat.card_eq_fintype_card,H,nd]
  have dI : Module.finrank F ↥(A ⊓ B)=2 := by
    let : Finite ↥(A ⊓ B) := Nat.finite_of_card_ne_zero (by rw [card]; decide)
    have H := FiniteField.pow_finrank_eq_natCard 3 ↥(A ⊓ B); rw [card] at H
    exact Nat.pow_right_injective (by decide : 1<3) H
  have x21 : x^21=x := by rw [show 21=5*4+1 by decide,pow_succ,pow_mul,hx.pow_eq_one]; simp
  have y21 : y^21=1 := by rw [show 21=7*3 by decide,pow_mul,hy.pow_eq_one,one_pow]
  have x15 : x^15=1 := by rw [show 15=5*3 by decide,pow_mul,hx.pow_eq_one,one_pow]
  have y15 : y^15=y := by rw [show 15=7*2+1 by decide,pow_succ,pow_mul,hy.pow_eq_one]; simp
  have xy21 : (x*y)^21=x := by rw [mul_pow,x21,y21,mul_one]
  have xy15 : (x*y)^15=y := by rw [mul_pow,x15,y15,one_mul]
  have hp : IsPrimitiveRoot (x*y) 35 := by
    refine ⟨?_,?_⟩
    · rw [mul_pow,show 35=5*7 by decide,pow_mul,hx.pow_eq_one,show 5*7=7*5 by decide,
        pow_mul,hy.pow_eq_one]; simp
    · intro n hn
      have d₅ := hx.dvd_of_pow_eq_one n (show x^n=1 by rw [←xy21,pow_right_comm,hn,one_pow])
      have d₇ := hy.dvd_of_pow_eq_one n (show y^n=1 by rw [←xy15,pow_right_comm,hn,one_pow])
      exact (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd d₅ d₇
  let L := (ZMod 3)⟮x*y⟯
  have lm : x*y ∈ L := mem_adjoin_simple_self (ZMod 3) (x*y)
  have join : A ⊔ B=L := by
    apply le_antisymm
    · apply sup_le <;> apply adjoin_simple_le_iff.mpr
      · exact xy21 ▸ (L.toSubalgebra.pow_mem lm 21)
      · exact xy15 ▸ (L.toSubalgebra.pow_mem lm 15)
    · apply adjoin_simple_le_iff.mpr
      exact (A ⊔ B).mul_mem ((show A ≤ A ⊔ B from le_sup_left) (mem_adjoin_simple_self (ZMod 3) x))
        ((show B ≤ A ⊔ B from le_sup_right) (mem_adjoin_simple_self (ZMod 3) y))
  refine ⟨da,db,eqn,dI,?_⟩; rw [join]
  exact (degC (by decide) hp (by decide)).trans
      (exact_order _ _ (by decide) (by decide +kernel) (by decide +kernel))

end IntermediateField
