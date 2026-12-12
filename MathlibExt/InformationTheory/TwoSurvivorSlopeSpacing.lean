/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **Optimal calibration spacing when only two slope readings may survive.**
Place $n+1$ calibration sites in a prescribed order between zero and one, including both
ends, with $n\ge1$. Reading $i$ has positive noise variance $v_i$ and the errors are
uncorrelated. If only sites $i,j$ survive, their difference quotient has standard deviation
$\sqrt{v_i+v_j}/(x_j-x_i)$. The least attainable worst standard deviation equals the sum
of the $n$ adjacent square roots. The unique optimal gaps are proportional to those roots.
At any positive proposed ceiling it suffices to test adjacent pairs, even with unequal noise.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses estimation for a specified linear design.
Proved here: ordered site placement for slope estimation under arbitrary two-site survival.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_survivor_slope_spacing (n : ℕ) (hn : 0 < n) (v : ℕ → ℝ) (vp : ∀ i, 0 < v i) :
    let d := fun i j => sqrt (v i+v j); let a := fun i => d i (i+1)
    let S := ∑ i∈range n,a i; let X := fun k => (∑ i∈range k,a i)/S
    let fit := fun (x : ℕ → ℝ) q => ∀ i j : ℕ,i<j → j≤n → d i j≤q*(x j-x i)
    X 0=0 ∧ X n=1 ∧ fit X S ∧ ∀ (x : ℕ → ℝ) q,0<q → x 0=0 → x n=1 →
      (fit x q ↔ ∀ i<n,a i≤q*(x (i+1)-x i)) ∧ (fit x q → S≤q ∧
        (S=q ↔ ∀ i<n,q*(x (i+1)-x i)=a i)) := by
  intro d a S X fit
  have dp i j : 0<d i j := sqrt_pos.mpr (add_pos (vp _) (vp _))
  have sp : 0<S := sum_pos (fun i _ => dp _ _) ⟨0,mem_range.mpr hn⟩
  have tri i j k : d i k≤d i j+d j k := by
    have z := sq_sqrt (add_pos (vp i) (vp k)).le
    have y := sq_sqrt (add_pos (vp i) (vp j)).le
    have x := sq_sqrt (add_pos (vp j) (vp k)).le
    have u : 0≤d i j+d j k := by linarith only [dp i j,dp j k]
    apply (sq_le_sq₀ (dp _ _).le u).mp
    change d i k^2=v i+v k at z; change d i j^2=v i+v j at y; change d j k^2=v j+v k at x
    nlinarith only [z,y,x,(vp j).le,mul_nonneg (dp i j).le (dp j k).le]
  have reduce (x : ℕ → ℝ) q : fit x q ↔ ∀ i<n,a i≤q*(x (i+1)-x i) := by
    constructor
    · intro all i hi; exact all i (i+1) (by omega) (by omega)
    · intro adj i j ij jn; induction j with
      | zero => omega
      | succ j ih =>
        by_cases eq : i=j
        · subst j; exact adj i (by omega)
        · have one := ih (by omega) (by omega); have two := adj j (by omega)
          have dist := tri i j (j+1); change d j (j+1)≤_ at two; linarith only [one,two,dist]
  have steps i : S*(X (i+1)-X i)=a i := by dsimp only [X]; rw [sum_range_succ]; field_simp; ring
  refine ⟨by simp [X],div_self sp.ne',(reduce _ _).mpr (fun i _ => (steps i).ge),?_⟩
  intro x q qp x₀ xₙ; refine ⟨reduce _ _,?_⟩; intro all; have adj := (reduce _ _).mp all
  let g := fun i => q*(x (i+1)-x i)-a i
  have gn i (hi : i∈range n) : 0≤g i := sub_nonneg.mpr (adj _ (mem_range.mp hi))
  have tel k : (∑ i∈range k,(x (i+1)-x i))=x k-x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  have difference : (∑ i∈range n,g i)=q-S := by
    dsimp only [g,S]; rw [sum_sub_distrib,←mul_sum,tel,x₀,xₙ]; ring
  have ns := sum_nonneg gn
  refine ⟨by linarith only [ns,difference],⟨?_,?_⟩⟩
  · intro eq i hi; rw [eq,sub_self] at difference
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg gn).mp difference i (mem_range.mpr hi))
  · intro eq
    have z := sum_eq_zero (s:=range n) (fun i hi => sub_eq_zero.mpr (eq i (mem_range.mp hi)))
    linarith only [z,difference]

end InformationTheory
