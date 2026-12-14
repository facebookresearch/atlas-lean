/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# Scheduled uniform resets prescribed by directed letter pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50, p. 37. Vadhan defines a contraction parameter for finite walks. The
rational transition tables and exact schedule-dependent residual are local.
-/

@[expose] public section

namespace MathlibExt.Probability.ScheduledUniformResetLanguage
open Finset Matrix

private abbrev Ω (A : Type*) := Option A × Bool

private def sign : Bool → ℚ := fun b ↦ if b then 1 else -1

private def lifts {A : Type*} (f : Option A → ℚ) (x : Ω A) := f x.1 * sign x.2

private theorem centered {A : Type*} [Fintype A] (f : Option A → ℚ) : ∑ x, lifts f x = 0 := by
  simp [Fintype.sum_prod_type,lifts,sign]

private def form {I : Type*} (j c : ℚ) (u v : I → ℚ) : Matrix I I ℚ :=
  Matrix.of (fun i k ↦ j+c*u i*v k)

private theorem combine {I : Type*} [Fintype I] (j c e : ℚ) (u v y z : I → ℚ)
    (mass : (Fintype.card I : ℚ) * j = 1) (vc : ∑ i, v i = 0) (yc : ∑ i, y i = 0) :
    form j c u v * form j e y z = form j (c*e*(∑ t,v t*y t)) u z := by
  ext i k; rw [Matrix.mul_apply]; dsimp only [form,Matrix.of_apply]
  have localId (t : I) : (j+c*u i*v t)*(j+e*y t*z k) =
      j*j+(c*u i*j)*v t+(j*e*z k)*y t+(c*e*u i*z k)*(v t*y t) := by ring
  simp only [localId, sum_add_distrib, ←mul_sum, vc, yc, mul_zero, add_zero, sum_const,
    card_univ, nsmul_eq_mul]
  calc
    _ = ((Fintype.card I : ℚ)*j)*j+(c*e*(∑ t,v t*y t))*u i*z k := by ring
    _ = _ := by rw [mass,one_mul]

/-- **Any directed adjacency rule can govern exactly which walk schedules avoid a uniform reset.**
Given a finite alphabet and any relation on ordered pairs of letters, assign one strictly
positive rational doubly stochastic transition table to each letter on twice as many
states as the alphabet plus a sentinel pair. Apply the tables in the order of a nonempty
word. If the word contains any forbidden adjacent pair then every starting state ends
uniformly. Otherwise a specified entry differs from uniform by exactly half the inverse
state count times the inverse state count to the number of subsequent letters. This entry
starts at the positive copy of the first letter and ends at the positive sentinel. Thus no
length or global word condition beyond the prescribed adjacent pairs can force a reset.
The relation can have loops, isolated letters, cycles and asymmetric edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50, p. 37. Vadhan defines a contraction parameter for finite walks. The
simultaneous positive kernels realizing an arbitrary exact-reset language are constructed here.
-/
theorem program {A : Type*} [Fintype A] [DecidableEq A] (E : A → A → Prop) :
    let I := Option A × Bool
    let j := ((Fintype.card I : ℚ))⁻¹
    ∃ K : A → Matrix I I ℚ,
      (∀ a i k, 0 < K a i k) ∧ (∀ a i, ∑ k, K a i k = 1) ∧ (∀ a k, ∑ i, K a i k = 1) ∧
      ∀ (a : A) (v : List A), let T := (List.map K (a::v)).prod
        (List.IsChain E (a::v) → T (some a,true) (none,true) = j+j/2*j^v.length) ∧
        (¬ List.IsChain E (a::v) → ∀ i k, T i k = j) := by
  classical
  intro I j
  let key := fun (a : A) (x : Option A) ↦ if x=some a then (1:ℚ) else 0
  let mask := fun (a : A) (x : Option A) ↦ x.elim (1:ℚ) (fun b ↦ if E a b then 1 else 0)
  let U := fun a ↦ lifts (key a); let V := fun a ↦ lifts (mask a)
  have mass : (Fintype.card I : ℚ)*j=1 := by dsimp only [j]; exact mul_inv_cancel₀ (by positivity)
  have jp : 0<j := by dsimp only [j]; positivity
  have overlap (a b : A) : (∑ t : I,V a t*U b t)=(if E a b then 2 else 0) := by
    change (∑ t : Ω A,lifts (mask a) t*lifts (key b) t)=_
    rw [Fintype.sum_prod_type]
    have fibre (x : Option A) :
        (∑ t : Bool, lifts (mask a) (x,t)*lifts (key b) (x,t)) =
          if x=some b then 2*mask a x else 0 := by
      by_cases h : x=some b <;> simp [lifts,key,sign,h]; ring
    simp_rw [fibre]; rw [Fintype.sum_ite_eq']; by_cases h : E a b <;> simp [mask,h]
  let K : A → Matrix I I ℚ := fun a ↦ form j (j/2) (U a) (V a)
  have bound (f : Option A → ℚ) (h : ∀ t,f t=0 ∨ f t=1) (i : Ω A) : |lifts f i|≤1 := by
    rcases i with ⟨t,b⟩; rcases h t with q|q <;> cases b <;> norm_num [lifts,sign,q]
  have ub (a i) : |U a i|≤1 := bound _ (fun t ↦ by by_cases h : t=some a <;> simp [key,h]) i
  have vb (a i) : |V a i|≤1 := by
    apply bound; intro t; cases t with
    | none => simp [mask]
    | some b => by_cases h : E a b <;> simp [mask,h]
  refine ⟨K,?_,?_,?_,?_⟩
  · intro a i k; change 0<j+j/2*U a i*V a k
    have h : |U a i*V a k|≤1 := by
      rw [abs_mul]
      simpa using mul_le_mul (ub a i) (vb a k) (abs_nonneg _) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 jp.le,jp]
  · intro a i; change (∑ k,(j+j/2*U a i*V a k))=1
    simp only [sum_add_distrib, ←mul_sum, V, centered, mul_zero, add_zero, sum_const,
      card_univ, nsmul_eq_mul]
    exact mass
  · intro a k; change (∑ i,(j+j/2*U a i*V a k))=1
    simp only [sum_add_distrib, ←sum_mul, ←mul_sum, U, centered, mul_zero, zero_mul,
      add_zero, sum_const, card_univ, nsmul_eq_mul]
    exact mass
  · have shape (v : List A) (a : A) : ∃ b : A,
        (List.map K (a::v)).prod =
          form j (if List.IsChain E (a::v) then j/2*j^v.length else 0) (U a) (V b) := by
      induction v generalizing a with
      | nil => exact ⟨a,by ext i k; simp [K]⟩
      | cons c v ih =>
        obtain ⟨b,eq⟩ := ih c; refine ⟨b,?_⟩
        rw [List.map_cons,List.prod_cons,eq]; dsimp only [K]
        rw [combine _ _ _ _ _ _ _ mass (centered _) (centered _),overlap]
        by_cases h : E a c <;> by_cases t : List.IsChain E (c::v) <;>
          simp [List.isChain_cons_cons,h,t,pow_succ]; congr 1; ring
    intro a v; obtain ⟨b,eq⟩ := shape v a; dsimp only; constructor
    · intro h; rw [eq]; simp [h,form,U,V,key,mask,lifts,sign]
    · intro h i k; rw [eq]; simp [h,form]

end MathlibExt.Probability.ScheduledUniformResetLanguage
