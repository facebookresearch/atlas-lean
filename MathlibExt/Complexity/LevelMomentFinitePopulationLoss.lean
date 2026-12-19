/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real Filter
open scoped Topology

private lemma chooseRatio (n k l : ℕ) (hn : k + l ≤ n) :
    ((n-k).choose l : ℝ)/(n.choose l:ℝ)=∏ i∈range l,(1-(k:ℝ)/(n-i:ℕ)) := by
  have nk : k≤n := by omega
  induction l with
  | zero => simp
  | succ l ih =>
    have e : l+k<n := by omega
    have next (N : ℕ) : ((N.choose (l+1)):ℝ) = (N.choose l:ℝ)*(N-l:ℕ)/(l+1) := by
      apply (eq_div_iff (by positivity)).mpr
      exact_mod_cast Nat.choose_succ_right_eq N l
    rw [prod_range_succ,← ih (by omega),next n,next (n-k)]
    have pos : 0< (n.choose l:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : l≤n)
    rw [Nat.cast_sub (by omega : l≤n-k),Nat.cast_sub nk,Nat.cast_sub (by omega : l≤n)]
    have d : 0<(n:ℝ)-l := sub_pos.mpr (by exact_mod_cast (by omega : l<n))
    field_simp; ring

/-- **Separating two uniform subsets gives the finite-population factor in the level moment bound.**
Put $k=3j$ and $n\ge2k$. The six-block multinomial from disjoint labeled $j$-sets, divided
by $\binom nk^2$, equals $(k!/(j!)^3)^2$ times $D=\binom{n-k}k/\binom nk$. This factor
lies between $1-k^2/(n-k+1)$ and $e^{-k^2/n}$ for $n>0$. Thus at fixed $j$ the ratio
tends to its stated factorial prefactor, without a dimension-independent asymptotic assumption.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.3(a–b), pp. 270–271, which asks to estimate a six-block
multinomial divided by a squared binomial coefficient. The exact finite-population correction
and its uniform finite bounds are proved here, without asserting a new Bonami inequality or
identifying the actual fourth moment with just this contribution. -/
theorem level_moment_finite_population_loss (j : ℕ) :
    let k := 3*j
    let M := fun n : ℕ => (n.factorial:ℝ)/((n-2*k).factorial*(j.factorial:ℝ)^6)/(n.choose k:ℝ)^2
    let A := ((k.factorial:ℝ)/(j.factorial:ℝ)^3)^2
    let D := fun n : ℕ => ((n-k).choose k:ℝ)/(n.choose k:ℝ)
    (∀ n, 2*k≤n → 0<n → M n=A*D n ∧
      1-(k:ℝ)^2/((n:ℝ)-k+1) ≤ D n ∧ D n ≤ exp (-(k:ℝ)^2/n) ∧ D n≤1) ∧
      Tendsto M atTop (𝓝 A) := by
  intro k M A D
  have finite n (hn : 2*k≤n) (np : 0<n) : M n=A*D n ∧
      1-(k:ℝ)^2/((n:ℝ)-k+1) ≤ D n ∧ D n ≤ exp (-(k:ℝ)^2/n) ∧ D n≤1 := by
    have hk : k≤n := by omega
    have c := Nat.choose_mul_factorial_mul_factorial (n := n) (k := k) hk
    have d := Nat.choose_mul_factorial_mul_factorial (n := n-k) (k := k) (by omega)
    rw [show n-k-k=n-2*k by omega] at d
    have nonzero : (n.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    constructor
    · dsimp only [M,A,D]; rw [← c,← d]; push_cast; field_simp
    have prod := chooseRatio n k k (by omega); change D n=_ at prod
    have nk : (k:ℝ)≤n := by exact_mod_cast hk
    have dn : 0<(n:ℝ)-k+1 := by linarith
    let x := (k:ℝ)/((n:ℝ)-k+1)
    have xp : 0≤x := div_nonneg (Nat.cast_nonneg _) dn.le
    have den (i : ℕ) (hi : i∈range k) : (k:ℝ) ≤ (n-i:ℕ) ∧ (k:ℝ)>0 := by
      have t := mem_range.mp hi; constructor <;> exact_mod_cast (by omega)
    have lb i (hi : i∈range k) : 1-x ≤ 1-(k:ℝ)/(n-i:ℕ) := by
      apply sub_le_sub_left; apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) dn
      have ik := mem_range.mp hi
      rw [Nat.cast_sub (by omega : i≤n)]; have h : (i:ℝ)+1≤k := by exact_mod_cast ik
      linarith
    have e : (2:ℝ)*k≤n := by exact_mod_cast hn
    have x1 : x≤1 := (div_le_one dn).mpr (by linarith)
    have low := Finset.prod_le_prod₀ (s := range k) (fun _ _ => sub_nonneg.mpr x1) lb
    simp only [prod_const,card_range] at low
    have bern := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) k
    have upper i (hi : i∈range k) : 1-(k:ℝ)/(n-i:ℕ) ≤ exp (-(k:ℝ)/n) := by
      rw [neg_div]; apply le_trans _ (one_sub_le_exp_neg ((k:ℝ)/n)); apply sub_le_sub_left
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) ((den i hi).2.trans_le (den i hi).1)
      exact_mod_cast (Nat.sub_le n i)
    have nn i (hi : i∈range k) := sub_nonneg.mpr
      ((div_le_one ((den i hi).2.trans_le (den i hi).1)).mpr (den i hi).1)
    have ub := Finset.prod_le_prod₀ (s := range k) nn upper
    simp only [prod_const,card_range,← exp_nat_mul,← prod] at ub
    refine ⟨?_,?_,?_⟩
    · rw [← prod] at low; apply le_trans _ low; convert bern using 1; dsimp [x]; ring
    · convert ub using 2; ring
    · dsimp only [D]; apply (div_le_one (by positivity)).mpr
      exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n k)
  refine ⟨finite,?_⟩
  have div : Tendsto (fun n : ℕ => (k:ℝ)^2/((n:ℝ)-k+1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop; simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h : Tendsto D atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using div.const_sub (1:ℝ)) tendsto_const_nhds
    ((eventually_ge_atTop (2*k+1)).mono fun n hn => (finite n (by omega) (by omega)).2.1)
    ((eventually_ge_atTop (2*k+1)).mono fun n hn => (finite n (by omega) (by omega)).2.2.2)
  have z := (eventually_ge_atTop (2*k+1)).mono fun n hn => (finite n (by omega) (by omega)).1.symm
  simpa using (h.const_mul A).congr' z

end MathlibExt.Complexity
