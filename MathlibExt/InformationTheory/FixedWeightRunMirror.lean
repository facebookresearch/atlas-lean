/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

namespace InformationTheory
open Finset

private theorem mirrorSum (a b e K : ℕ) (bound : b ≤ K) :
    (∑ j ∈ range (K+1),a.choose j*(b+e).choose (j+e))=(a+(b+e)).choose b := by
  rw [Nat.add_choose_eq,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : range (b+1) ⊆ range (K+1) := range_mono (by omega)
  rw [←sum_subset h (fun j hj out => by
    have z : b+e<j+e := by simp only [mem_range] at out; omega
    rw [Nat.choose_eq_zero_of_lt z,mul_zero])]
  apply sum_congr rfl; intro j hj; have l := mem_range_succ_iff.mp hj
  rw [←Nat.choose_symm (show j+e≤b+e by omega),show b+e-(j+e)=b-j by omega]

/-- **A run-count histogram identifies Hamming weight only up to reflection.**
Randomly order $a+1$ ones and $b$ zeros. For $j+1$ runs of ones there are $j$ cuts among
the $a$ interior one-gaps and $j+1$ occupied slots among the $b+1$ slots around the zeros.
The normalized run law is invariant under exchanging $a$ and $b$, even though the word
weight changes from $a+1$ to $b+1$. Its mean is $(a+1)(b+1)/(a+b+1)$. At a known word
length, equality of mean run counts already implies equality of the full histograms:
the two one-counts must agree or sum to one more than the length.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.14, p. 268 (enumerating words at fixed Hamming weight).
Proved here: the run histogram, its mean, and the reflection ambiguity.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_weight_run_mirror (a b : ℕ) :
    let P := fun (u v j : ℕ) => (u.choose j:ℝ)*((v+1).choose (j+1):ℝ)/((u+v+1).choose v:ℝ)
    let M := fun u v => ∑ j ∈ range (u+v+1),(j+1:ℝ)*P u v j
    (∑ j ∈ range (a+b+1),P a b j)=1 ∧ M a b=(a+1:ℝ)*(b+1:ℝ)/(a+b+1:ℝ) ∧
      ∀ u v : ℕ,u+v=a+b → ((∀ j,P a b j=P u v j) ↔ M a b=M u v) ∧
        (M a b=M u v ↔ (a=u ∧ b=v) ∨ (a=v ∧ b=u)) := by
  intro P M
  have nz u v : 0<((u+v+1).choose v:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have sym (u v : ℕ) : (u+v).choose u=(v+u).choose v := by
    rw [Nat.add_comm v u,←Nat.choose_symm (show u≤u+v by omega),Nat.add_sub_cancel_left]
  have weighted (u v j : ℕ) : (j+1:ℝ)*P u v j=
      ((v+1:ℝ)*(u.choose j:ℝ)*(v.choose j:ℝ))/((u+v+1).choose v:ℝ) := by
    have h := Nat.add_one_mul_choose_eq v j; dsimp only [P]
    have eq : (v+1:ℝ)*(v.choose j:ℝ)=((v+1).choose (j+1):ℝ)*(j+1:ℝ) := by exact_mod_cast h
    rw [show (j+1:ℝ)*((u.choose j:ℝ)*((v+1).choose (j+1):ℝ)/((u+v+1).choose v:ℝ))=
      (u.choose j:ℝ)*(((v+1).choose (j+1):ℝ)*(j+1))/((u+v+1).choose v:ℝ) by ring,←eq]; ring
  have den (u v : ℕ) : ((u+v).choose v:ℝ)*(u+v+1:ℝ)=((u+v+1).choose v:ℝ)*(u+1:ℝ) := by
    have z := Nat.choose_mul_succ_eq (u+v) v; rw [show u+v+1-v=u+1 by omega] at z; exact_mod_cast z
  have mean u v : M u v=(u+1:ℝ)*(v+1:ℝ)/(u+v+1:ℝ) := by
    dsimp only [M]; simp_rw [weighted,←sum_div,mul_assoc,←mul_sum,←Nat.cast_mul,←Nat.cast_sum]
    rw [show (∑ j ∈ range (u+v+1),u.choose j*v.choose j)=(u+v).choose v from by
      simpa using mirrorSum u v 0 (u+v) (by omega)]
    apply (div_eq_div_iff (nz u v).ne' (by positivity)).mpr
    linear_combination (v+1:ℝ)*den u v
  have mirrors u v j : P u v j=P v u j := by
    apply mul_left_cancel₀ (by positivity : (j+1:ℝ)≠0)
    rw [weighted,weighted]; field_simp [(nz u v).ne',(nz v u).ne']
    have d := den u v; have e := den v u
    rw [Nat.add_comm v u] at e
    have sn : (u+v).choose u=(u+v).choose v := by rw [sym u v,Nat.add_comm v u]
    rw [sn] at e
    have z : (v+1:ℝ)*((v+u+1).choose u:ℝ)=(u+1:ℝ)*((u+v+1).choose v:ℝ) := by
      rw [Nat.add_comm v u]; linarith only [e,d]
    linear_combination (u.choose j:ℝ)*(v.choose j:ℝ)*z
  refine ⟨?_,mean a b,?_⟩
  · dsimp only [P]; rw [←sum_div]; simp_rw [←Nat.cast_mul,←Nat.cast_sum]
    have h := mirrorSum a b 1 (a+b) (by omega); rw [←Nat.add_assoc] at h
    rw [h,div_self (nz a b).ne']
  · intro u v len
    have L : (u:ℝ)+v=a+b := by exact_mod_cast len
    have char : M a b=M u v ↔ (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
      rw [mean,mean,L]; constructor
      · intro h; have e := (div_left_inj₀ (by positivity : (a+b+1:ℝ)≠0)).mp h
        have z : ((a:ℝ)-u)*(a-v)=0 := by linear_combination -(a+1:ℝ)*L-e
        rcases mul_eq_zero.mp z with z|z
        · have za : a=u := by exact_mod_cast sub_eq_zero.mp z
          exact Or.inl ⟨za,by omega⟩
        · have za : a=v := by exact_mod_cast sub_eq_zero.mp z
          exact Or.inr ⟨za,by omega⟩
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> ring
    refine ⟨⟨fun eq => ?_,fun e => ?_⟩,char⟩
    · dsimp only [M]; simp_rw [eq,len]
    · rcases char.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact fun _ => rfl
      · exact mirrors _ _

end InformationTheory
