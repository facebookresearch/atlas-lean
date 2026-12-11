/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A monotone event has a unique mixture of count-threshold response curves.**
Permute $n$ coordinates uniformly, draw a binomial count independently, and test the event
on that prefix. For an increasing event rejecting the empty prefix and accepting the full
one, the acceptance curve is a probability mixture of the $k$-of-$n$ curves, $1\le k\le n$.
The weight at $k$ is the fraction of orders in which the event first accepts on step $k$;
it is positive exactly when such an order exists. Agreement at all positive bias odds fixes
every mixture weight, even among real coefficients not assumed to be probabilities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), pp. 239–240, compares sampling by Hamming layers,
random monotone paths and product biases. The unique decomposition of a monotone event response
as a mixture of count-threshold responses and the characterization of zero threshold weights are
proved here. -/
theorem monotone_layer_threshold_mixture (n : ℕ) (F : Finset (Fin n) → Bool) (mono : Monotone F)
    (start : F ∅ = false) (stop : F univ = true) :
    let A := fun (π : Equiv.Perm (Fin n)) (k : ℕ) => univ.filter fun i => (π i).val<k
    let L := fun k => 𝔼 π,if F (A π k) then (1:ℝ) else 0
    let w := fun k => L (k+1)-L k
    let B := fun (t : ℝ) (j : Fin (n+1)) => t^j.val*(n.choose j.val:ℝ)/(1+t)^n
    let R := fun t => ∑ j : Fin (n+1),B t j*L j.val
    let T := fun k t => ∑ j : Fin (n+1),if k<j.val then B t j else 0
    (∀ k,w k=𝔼 π,if F (A π k)=false ∧ F (A π (k+1))=true then (1:ℝ) else 0) ∧
      (∀ k,0≤w k) ∧ (∑ k∈range n,w k)=1 ∧
      (∀ k,0<w k ↔ ∃ π,F (A π k)=false ∧ F (A π (k+1))=true) ∧
      ∀ c : ℕ → ℝ,(∀ t : ℝ,0<t → R t=∑ k∈range n,c k*T k t) ↔ ∀ k<n,c k=w k := by
  classical
  intro A L w B R T
  have first π : A π 0=∅ := by simp [A]
  have last π : A π n=univ := by ext i; simp [A]
  have L0 : L 0=0 := by simp [L,first,start]
  have Ln : L n=1 := by simp [L,last,stop]
  let d := fun π k => if F (A π k)=false ∧ F (A π (k+1))=true then (1:ℝ) else 0
  have dif π k : (if F (A π (k+1)) then (1:ℝ) else 0)-(if F (A π k) then 1 else 0)=d π k := by
    have le : F (A π k) ≤ F (A π (k+1)) := mono (show A π k⊆A π (k+1) from
      fun i h => mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_lt (mem_filter.mp h).2⟩)
    dsimp only [d]; cases h : F (A π k) <;> cases j : F (A π (k+1)) <;> simp_all [Bool.le_iff_imp]
  have actual k : w k=𝔼 π,d π k := by dsimp only [w,L]; rw [←expect_sub_distrib]; simp_rw [dif]
  have cum j : (∑ k∈range j,w k)=L j := by induction j with
    | zero => simp [L0]
    | succ j ih => rw [sum_range_succ,ih]; dsimp only [w]; ring
  have expansion (c : ℕ → ℝ) t : (∑ k∈range n,c k*T k t)=
      ∑ j : Fin (n+1),B t j*(∑ k∈range j.val,c k) := by
    dsimp only [T]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    have eq : (range n).filter (fun k => k<j.val)=range j.val := by
      ext k; simp only [mem_filter,mem_range]; have hj := j.isLt; omega
    simp only [mul_ite,mul_zero,←sum_filter,eq]; apply sum_congr rfl; intro k _; ring
  refine ⟨actual,?_,(cum n).trans Ln,?_,?_⟩
  · intro k; rw [actual]; apply expect_nonneg; intro π _; dsimp [d]; split_ifs <;> norm_num
  · intro k; rw [actual]; dsimp only [d]; rw [expect_eq_sum_div_card]; constructor
    · intro h; by_contra! none
      have zero π : ¬(F (A π k)=false ∧ F (A π (k+1))=true) := fun z => (none π z.1) z.2
      simp [zero] at h
    · rintro ⟨π,left,right⟩; apply div_pos _ (by exact_mod_cast Fintype.card_pos)
      apply sum_pos' (fun _ _ => by split_ifs <;> norm_num)
      exact ⟨π,mem_univ _,by simp [left,right]⟩
  · intro c; constructor
    · intro hyp; let z := fun j : Fin (n+1) => (j.val:ℝ)+1
      have inj : Function.Injective z := fun i j e =>
        Fin.ext (by dsimp only [z] at e; exact_mod_cast add_right_cancel e)
      let δ := fun j : Fin (n+1) => (n.choose j.val:ℝ)*(L j.val-∑ k∈range j.val,c k)
      have zero := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (v := δ) inj (fun i => by
        have pos : 0<z i := by dsimp [z]; positivity
        have eq := hyp (z i) pos; rw [expansion] at eq; dsimp only [R,B] at eq
        have den : (1+z i)^n≠0 := by positivity
        simp_rw [div_mul_eq_mul_div,←sum_div] at eq; have num := (div_left_inj₀ den).mp eq
        dsimp only [δ]; simp_rw [mul_sub,←mul_assoc,sum_sub_distrib]; exact sub_eq_zero.mpr num)
      have pre j (le : j≤n) : L j=∑ k∈range j,c k := by
        have e := congrFun zero ⟨j,Nat.lt_succ_of_le le⟩; change (n.choose j:ℝ)*_=0 at e
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.choose_pos le).ne'))
      intro k hk; dsimp only [w]; rw [pre (k+1) hk,pre k hk.le,sum_range_succ]; ring
    · intro correct t _; rw [expansion]; dsimp only [R]; apply sum_congr rfl; intro j _
      rw [sum_congr rfl (fun k hk => correct k
        (lt_of_lt_of_le (mem_range.mp hk) (Nat.le_of_lt_succ j.isLt))),cum]

end BooleanCube
