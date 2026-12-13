/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Paired polynomial zero tests under an involution

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial evaluation and root bounds, pp. 13–15. Vadhan samples evaluation points to test
polynomial identities. The full finite double-zero spectrum for an involutive second query is
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.InvolutiveZeroPairSpectrum
open Finset Polynomial
variable {F : Type*} [Field F]

/-- **Root indices in one class of evaluation sites.** A finite involutive schedule has
one list of fixed points and two equally long lists paired by matching index. Apply this
root filter separately to each of those lists. The counts refer to ordered starting sites,
so a fully zero pair contributes two successful double-zero tests.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial evaluation and root bounds, pp. 13–15. Vadhan tests a polynomial by evaluation.
The three root filters for an involutive two-probe schedule are defined here. -/
noncomputable def hits {I : Type*} [Fintype I] (p : F[X]) (x : I → F) : Finset I := by
  classical exact univ.filter (fun i ↦ p.eval (x i)=0)

private noncomputable def vanish {I : Type*} (S : Finset I) (x : I → F) : F[X] :=
  ∏ i ∈ S,(X-C (x i))

private theorem atPoint {I : Type*} (S : Finset I) (x : I → F) (y : F) :
    (vanish S x).eval y=0 ↔ ∃ i∈S,y=x i := by
  classical simp [vanish,eval_prod,prod_eq_zero_iff,sub_eq_zero]

private theorem size {I : Type*} (S : Finset I) (x : I → F) : (vanish S x).natDegree=S.card := by
  classical
  rw [vanish,natDegree_prod _ _ (fun i _ ↦ (monic_X_sub_C (x i)).ne_zero)]; simp

/-- **Every feasible fixed-point and paired-root count is attained at exactly the stated degree.**
Suppose the finitely many fixed sites and both members of every two-cycle are all different
field points. For exactly $d$ sampled roots, the double-zero count $h$ ranges precisely over
$h=f+2b$, where $f$ fixed sites are roots, $b$ pairs have both roots, and $s$ other pairs have
one root, with $d=f+2b+s$. These counts must fit the available fixed sites and pairs. Every
admissible combination occurs for a monic polynomial of degree exactly $d$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial evaluation and root bounds, pp. 13–15. Vadhan bounds the number of zeros of a
nonzero polynomial. The full finite two-query spectrum under involutive probes and polynomial
attainment are proved here. -/
theorem spectrum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (x : I ⊕ (J ⊕ J) → F) (inj : Function.Injective x) (d h : ℕ) :
    let a := fun i ↦ x (.inl i); let b := fun j ↦ x (.inr (.inl j))
    let c := fun j ↦ x (.inr (.inr j))
    (∃ p : F[X],p.Monic ∧ p.natDegree=d ∧ (hits p a).card+(hits p b).card+(hits p c).card=d ∧
      (hits p a).card+2*((hits p b)∩(hits p c)).card=h) ↔
      ∃ f B s : ℕ,f ≤ Fintype.card I ∧ B+s ≤ Fintype.card J ∧ d=f+2*B+s ∧ h=f+2*B := by
  classical
  intro a b c; constructor
  · rintro ⟨p,_,_,sz,dh⟩; let V := hits p b; let W := hits p c
    let f := (hits p a).card; let B := (V∩W).card; let s := (V∪W).card-B
    have ub : (V∪W).card ≤ Fintype.card J := card_le_univ _
    have le : B ≤ (V∪W).card :=
      card_le_card (Finset.Subset.trans inter_subset_left subset_union_left)
    have tally := card_union_add_card_inter V W; change f+V.card+W.card=d at sz
    change f+2*B=h at dh; change (V∪W).card+B=V.card+W.card at tally
    exact ⟨f,B,s,card_le_univ _,by dsimp [s]; omega,by dsimp [s]; omega,dh.symm⟩
  · rintro ⟨f,B,s,small,room,rfl,rfl⟩
    obtain ⟨U,_,us⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using small)
    obtain ⟨V,_,vs⟩ := exists_subset_card_eq (s := (univ : Finset J)) (by simpa using room)
    obtain ⟨W,sub,ws⟩ := exists_subset_card_eq (s := V) (by omega : B ≤ V.card)
    let T := U.disjSum (V.disjSum W); let p := vanish T x
    have roots (i : I ⊕ (J ⊕ J)) : p.eval (x i)=0 ↔ i∈T := by
      rw [atPoint]; constructor
      · rintro ⟨j,hj,eq⟩; exact inj eq ▸ hj
      · intro hi; exact ⟨i,hi,rfl⟩
    have u : hits p a=U := by ext i; simp [hits,a,roots,T]
    have v : hits p b=V := by ext j; simp [hits,b,roots,T]
    have w : hits p c=W := by ext j; simp [hits,c,roots,T]
    refine ⟨p,monic_prod_X_sub_C _ _,?_,?_,?_⟩
    · rw [size]; simp only [T,card_disjSum,us,vs,ws]; omega
    · rw [u,v,w,us,vs,ws]; omega
    · rw [u,v,w,inter_eq_right.mpr sub,us,ws]

end MathlibExt.Combinatorics.InvolutiveZeroPairSpectrum
