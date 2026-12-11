/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

private lemma integrate_at {A : Type*} [Fintype A] [Nonempty A] {n : ℕ} (p : A → ℝ)
    (g : (Fin n → A) → ℝ) (i : Fin n) (z : ∀ y, (∑ a, p a * g (Function.update y i a)) = 0) :
    (∑ y, (∏ j, p (y j)) * g y) = 0 := by
  classical
  let e := Equiv.funSplitAt i A
  let fill (b : {j : Fin n // j ≠ i} → A) := e.symm (Classical.arbitrary A,b)
  have replace b a : e.symm (a,b) = Function.update (fill b) i a := by
    apply e.injective; rw [Equiv.apply_symm_apply]; ext
    · simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
    · rename_i j; simp [fill,e,Equiv.funSplitAt,Equiv.piSplitAt,j.property]
  rw [← e.symm.sum_comp (fun y => (∏ j,p (y j))*g y),Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero; intro b _; let w := ∏ j ∈ univ.erase i,p (fill b j)
  have fac a : (∏ j,p ((e.symm (a,b)) j))=w*p a := by
    rw [replace, ← prod_erase_mul _ _ (mem_univ i),Function.update_self]; congr 1
    apply prod_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp_rw [fac,replace,mul_assoc, ← mul_sum,z,mul_zero]

open Classical in
/-- **Unique orthogonal interactions of a test on independent symbols.**
Draw $n$ symbols independently from the same positive law on a finite nonempty alphabet.
Every real response is the unique sum of pieces indexed by coordinate sets $S$ such that
each piece depends only on $S$ and is orthogonal to every test on a proper subset of $S$.
Orthogonality means zero mean product. In fact the tests may depend on any set missing
an element of $S$, and different pieces are mutually orthogonal. The sum of the pieces
inside $J$ gives the conditional mean at prescribed symbols on $J$: its density relative
to the original law is the product of the normalized matching indicators there. Each
piece depends linearly on the response.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 8.35, pp. 218–219. -/
theorem product_test_interactions {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] (n : ℕ)
    (p : A → ℝ) (hp : ∀ a, 0 < p a) (mass : ∑ a, p a = 1) :
    let dep := fun (S : Finset (Fin n)) (g : (Fin n → A) → ℝ) =>
      ∀ x y, (∀ i ∈ S, x i = y i) → g x = g y
    let dot := fun (g h : (Fin n → A) → ℝ) => ∑ y, (∏ i, p (y i)) * g y * h y
    let keep := fun (J : Finset (Fin n)) (g : (Fin n → A) → ℝ) (x : Fin n → A) => ∑ y : Fin n → A,
      (∏ i, p (y i)) * g y * ∏ i ∈ J, (if x i = y i then (p (x i))⁻¹ else 0)
    ∃ part : Finset (Fin n) → ((Fin n → A) → ℝ) → (Fin n → A) → ℝ,
      (∀ S f g (c : ℝ) x, part S (fun y => c*f y+g y) x = c*part S f x+part S g x) ∧
      ∀ f : (Fin n → A) → ℝ, (∀ x, (∑ S, part S f x) = f x) ∧ (∀ S, dep S (part S f)) ∧
        (∀ S T g, ¬ S ⊆ T → dep T g → dot (part S f) g = 0) ∧
        (∀ S T, S ≠ T → dot (part S f) (part T f) = 0) ∧
        (∀ J x, (∑ S ∈ J.powerset, part S f x) = keep J f x) ∧
        ∀ u : Finset (Fin n) → (Fin n → A) → ℝ, (∀ x, (∑ S, u S x) = f x) → (∀ S, dep S (u S)) →
          (∀ S T g, T ⊂ S → dep T g → dot (u S) g = 0) → ∀ S, u S = part S f := by
  classical
  intro dep dot keep
  let X := Fin n → A
  let w (y : X) := ∏ i,p (y i)
  let K (a b : A) := if a=b then (p a)⁻¹ else 0
  let Q (S : Finset (Fin n)) (x y : X) := ∏ i ∈ S,(K (x i) (y i)-1)
  let D S (f : X → ℝ) x := ∑ y,w y*f y*Q S x y
  have ds (S) (y : X) : dep S (fun x => Q S x y) := by
    intro x z agree; apply prod_congr rfl; intro i hi; rw [agree i hi]
  have symm (S) (x y : X) : Q S x y=Q S y x := by
    apply prod_congr rfl; intro i _; by_cases e : x i=y i <;> simp [K,e,eq_comm]
  have depends S f : dep S (D S f) := by
    intro x z agree; apply sum_congr rfl; intro y _; exact congrArg (w y*f y*·) (ds S y x z agree)
  have proj J (f : X → ℝ) x : (∑ S ∈ J.powerset,D S f x)=keep J f x := by
    dsimp only [D,keep]; rw [sum_comm]; apply sum_congr rfl; intro y _
    rw [← mul_sum]; congr 1
    simpa only [sub_add_cancel] using (Finset.prod_add_one (f := fun i => K (x i) (y i)-1) J).symm
  have total (f : X → ℝ) x : (∑ S,D S f x)=f x := by
    have P := proj univ f x; simp only [powerset_univ] at P; rw [P]; dsimp only [keep]
    have W (y : X) : w y*(∏ i,K (x i) (y i))=if x=y then 1 else 0 := by
      dsimp only [w]; rw [← prod_mul_distrib]; by_cases e : x=y
      · simp [e,K,(hp _).ne']
      · obtain ⟨i,h⟩ := Function.ne_iff.mp e
        rw [ite_eq_right e]; apply prod_eq_zero (mem_univ i); simp [K,h]
    change (∑ y,w y*f y*∏ i,K (x i) (y i))=_
    simp_rw [show ∀ y,w y*f y*(∏ i,K (x i) (y i))=f y*(w y*∏ i,K (x i) (y i)) by intro; ring,
      W,mul_ite]; simp
  have kill S T (f : X → ℝ) (miss : ¬ S⊆T) (depT : dep T f) x : D S f x=0 := by
    obtain ⟨i,ins,out⟩ := not_subset.mp miss
    change (∑ y,w y*f y*Q S x y)=0
    simp only [mul_assoc]; apply integrate_at p _ i; intro y
    let R := ∏ j ∈ S.erase i,(K (x j) (y j)-1)
    have fac a : Q S x (Function.update y i a)=R*(K (x i) a-1) := by
      dsimp only [Q]; rw [← prod_erase_mul _ _ ins,Function.update_self]; congr 1
      apply prod_congr rfl; intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have fix a : f (Function.update y i a)=f y := by
      apply depT; intro j hj; apply Function.update_of_ne; rintro rfl; exact out hj
    have avg : (∑ a,p a*(K (x i) a-1))=0 := by
      simp [K,mul_sub,mul_ite,sum_sub_distrib,mass,(hp _).ne']
    have rearr a : p a*(f y*(R*(K (x i) a-1)))=(f y*R)*(p a*(K (x i) a-1)) := by ring
    simp_rw [fac,fix,rearr, ← mul_sum,avg,mul_zero]
  have adj S (f g : X → ℝ) : dot (D S f) g=dot f (D S g) := by
    dsimp only [dot,D]; simp only [mul_sum,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _; rw [symm S y x]; dsimp only [w]; ring
  have ortho S T (f g : X → ℝ) (miss : ¬ S⊆T) (h : dep T g) : dot (D S f) g=0 := by
    rw [adj]; dsimp only [dot]; simp_rw [kill S T g miss h]; simp
  refine ⟨D,?_,fun f => ⟨total f,fun S => depends S f,fun S T g => ortho S T f g,?_,
    fun J => proj J f,?_⟩⟩
  · intro S f g c x; dsimp only [D]; rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intros; ring
  · intro S T ne; by_cases h : S⊆T
    · have other := ortho T S f (D S f) (fun h' => ne (Subset.antisymm h h')) (depends S f)
      convert other using 1; apply sum_congr rfl; intros; ring
    · exact ortho S T f _ h (depends T f)
  · intro u recover support orth
    have off S T (ne : S≠T) x : D S (u T) x=0 := by
      by_cases sub : S⊆T
      · have Z := orth T S (Q S x) (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
          (by intro a b agree; rw [symm S x a,symm S x b]; exact ds S x a b agree)
        exact Z
      · exact kill S T _ sub (support T) x
    intro S; funext x
    have only (T) : (∑ U,D U (u T) x)=D T (u T) x := sum_eq_single T
      (fun U _ ne => off U T ne x) (by simp)
    rw [← total (u S) x,only]; dsimp only [D]; conv_rhs => enter [2,y,1,2]; rw [← recover y]
    simp only [mul_sum,sum_mul]; rw [sum_comm]; symm; apply sum_eq_single S
    · intro T _ ne; exact off S T ne.symm x
    · simp

end MathlibExt.Complexity
