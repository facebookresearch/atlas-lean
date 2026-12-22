/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-bucket routing from three-key unanimity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address laws and collisions, pp. 64–67. Vadhan studies random address maps
and collisions. The independent two-bucket model and five-key threshold for triple-only
identification are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FiveKeyUnanimityRoutingInverse
open Finset
variable {I : Type*}

/-- **Three-key probability of a common address.** With independent binary
addresses and signed biases $u,v,w$, add the probabilities that all three take bucket zero
or that all three take bucket one. Neither the winning bucket nor any pair result is seen.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address laws and collisions, pp. 64–67. Vadhan studies random hash
addresses. This triple-only observation for independent keys is defined here. -/
noncomputable def meet (u v w : ℝ) := ((1+u)*(1+v)*(1+w)+(1-u)*(1-v)*(1-w))/8

/-- **Five keys suffice for routing recovery from unlabeled triple collisions.**
On at least five keys, equal triple unanimity probabilities force every pair bias product
to agree. If three distinct biases are nonzero, the alternative bias vector must be the
original or its global negative. Four keys do not suffice even for nonzero biases strictly
between minus and plus one. The algebraic identification also holds for signed inputs
outside that interval, without interpreting the readouts as probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random address laws and collisions, pp. 64–67. Vadhan discusses random address maps
and collisions. This inverse from distinct triples and the four-key obstruction are proved here.
-/
theorem inverse [Fintype I] (many : 5 ≤ Fintype.card I) (x y : I → ℝ) :
    let data := fun {J : Type} (f g : J → ℝ) ↦ ∀ i j k,i≠j → i≠k → j≠k →
      meet (f i) (f j) (f k)=meet (g i) (g j) (g k)
    ((∀ i j k,i≠j → i≠k → j≠k → meet (x i) (x j) (x k)=meet (y i) (y j) (y k)) ↔
      ∀ i j,i≠j → x i*x j=y i*y j) ∧
      ((∀ i j,i≠j → x i*x j=y i*y j) → ∀ a b c,a≠b → a≠c → b≠c →
        x a≠0 → x b≠0 → x c≠0 → x=y ∨ ∀ i,x i= -y i) ∧
      ∃ u v : Fin 4 → ℝ,data u v ∧ u≠v ∧ ¬(∀ i,u i= -v i) ∧
        ∀ i,0 < |u i| ∧ |u i| < 1 ∧ 0 < |v i| ∧ |v i| < 1 := by
  classical
  intro data
  let E := fun i j ↦ x i*x j-y i*y j
  have tri i j k : meet (x i) (x j) (x k)=meet (y i) (y j) (y k) ↔ E i j+E i k+E j k=0 := by
    dsimp [E,meet]; constructor <;> intro h
    · linear_combination 4*h
    · linear_combination h/4
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro obs i j ne; let pool := (univ : Finset I) \ {i,j}
    have size : 3 ≤ pool.card := by
      dsimp [pool]; rw [card_sdiff_of_subset (subset_univ _),card_univ]
      have h := card_le_two (a := i) (b := j); omega
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq size
    obtain ⟨k,l,m,kl,km,lm,eq⟩ := card_eq_three.mp sz
    have outside z (hz : z∈T) : i≠z ∧ j≠z := by
      have h := (mem_sdiff.mp (sub hz)).2; simpa [eq_comm] using h
    have K := outside k (by simp [eq]); have L := outside l (by simp [eq])
    have M := outside m (by simp [eq])
    have z a b c (ab : a≠b) (ac : a≠c) (bc : b≠c) := (tri a b c).mp (obs _ _ _ ab ac bc)
    apply sub_eq_zero.mp; change E i j=0
    linarith only [z i j k ne K.1 K.2,z i j l ne L.1 L.2,z i j m ne M.1 M.2,
      z i k l K.1 L.1 kl,z i k m K.1 M.1 km,z i l m L.1 M.1 lm,
      z j k l K.2 L.2 kl,z j k m K.2 M.2 km,z j l m L.2 M.2 lm,z k l m kl km lm]
  · intro h i j k ij ik jk; apply (tri i j k).mpr; simp [E,h i j ij,h i k ik,h j k jk]
  · intro h a b c ab ac bc xa xb xc
    have p := h a b ab; have q := h a c ac; have r := h b c bc
    have eq : x a^2=y a^2 := by
      apply mul_right_cancel₀ (mul_ne_zero xb xc); calc
        x a^2*(x b*x c)=(x a*x b)*(x a*x c) := by ring
        _ =(y a*y b)*(y a*y c) := by rw [p,q]
        _ =y a^2*(x b*x c) := by rw [r]; ring
    have zz : (x a-y a)*(x a+y a)=0 := by linear_combination eq
    rcases mul_eq_zero.mp zz with e|e
    · left; funext i; have same := sub_eq_zero.mp e; by_cases ai : a=i; · rwa [← ai]
      apply mul_left_cancel₀ xa; rw [h a i ai,same]
    · right; intro i; by_cases ai : a=i; · rw [← ai]; linarith only [e]
      apply mul_left_cancel₀ xa; have t := h a i ai; linear_combination t+y i*e
  · let u : Fin 4 → ℝ := ![1/2,1/2,-1/2,-1/2]; let v : Fin 4 → ℝ := ![1/2,-1/2,1/2,-1/2]
    refine ⟨u,v,?_,?_,?_,?_⟩
    · intro i j k ij ik jk; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [u,v,meet] at *
    · intro e; have z := congrFun e 1; norm_num [u,v] at z
    · intro e; have z := e 0; norm_num [u,v] at z
    · intro i; fin_cases i <;> norm_num [u,v]

end MathlibExt.Combinatorics.FiveKeyUnanimityRoutingInverse
