/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Set

/-- **Capacity under an input-cost ceiling.** For a channel $W$ on nonempty finite input and
finite output alphabets with a real symbol cost $c$, constrain the input law $p$ by
$E_p c\le B$. The feasible budgets are exactly those at least the smallest symbol cost. At
every feasible budget the maximum of $I(p;W)=H(pW)-\sum_x p_x H(W_x)$ is attained, where
$H$ is Shannon entropy in nats. This capacity is nondecreasing and concave on its feasible
interval, and continuous at every budget strictly above the minimum cost.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §20.1, Definition 20.3 and Proposition 20.4, p. 396, for admissible budgets,
monotonicity, concavity and interior continuity in the finite case. Attainment at every feasible
budget, including the minimum, is proved here by compactness of the finite constrained simplex.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_capacity_cost {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (W : X → Y → ℝ) (hw : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) (c : X → ℝ) :
    let m := (univ : Finset X).inf' univ_nonempty c
    let cost := fun p : X → ℝ => ∑ x, p x*c x
    let out := fun (p : X → ℝ) y => ∑ x, p x*W x y
    let I := fun p => (∑ y, negMulLog (out p y)) - ∑ x, p x*∑ y, negMulLog (W x y)
    let law := {p : X → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}
    let S := fun b => {p ∈ law | cost p ≤ b}
    let C := fun b => sSup (I '' S b)
    (∀ p ∈ law, ∑ y, out p y = 1) ∧ (∀ b, (S b).Nonempty ↔ m ≤ b) ∧
      (∀ b, m ≤ b → ∃ p ∈ S b, C b = I p) ∧ MonotoneOn C (Ici m) ∧
      ConcaveOn ℝ (Ici m) C ∧ ContinuousOn C (Ioi m) := by
  classical
  intro m cost out I law S C
  have cc : Continuous cost := by dsimp [cost]; fun_prop
  have ci : Continuous I := by dsimp [I,out]; fun_prop
  have cl : IsClosed law := by
    change IsClosed ({p : X → ℝ | ∀ x, 0 ≤ p x} ∩ {p | ∑ x, p x = 1})
    rw [show {p : X → ℝ | ∀ x, 0 ≤ p x} = ⋂ x, {p | 0 ≤ p x} by ext; simp]
    exact (isClosed_iInter (fun x : X => isClosed_le continuous_const
      (continuous_apply x : Continuous fun p : X → ℝ => p x))).inter
      (isClosed_eq (by fun_prop : Continuous fun p : X → ℝ => ∑ x, p x) continuous_const)
  have cmp : IsCompact law := isCompact_Icc.of_isClosed_subset cl (fun p hp =>
    ⟨hp.1,fun x => (single_le_sum (fun z (_ : z ∈ Finset.univ) => hp.1 z)
      (mem_univ x)).trans_eq hp.2⟩ :
    law ⊆ Icc (0 : X → ℝ) 1)
  have compact b : IsCompact (S b) := cmp.inter_right (isClosed_le cc continuous_const)
  have feas b : (S b).Nonempty ↔ m ≤ b := by
    constructor
    · rintro ⟨p,⟨p0,ps⟩,h⟩
      have e := sum_le_sum (s := univ) fun x _ =>
        mul_le_mul_of_nonneg_left (inf'_le c (mem_univ x)) (p0 x)
      change (∑ x, p x*m) ≤ cost p at e
      rw [← sum_mul,ps,one_mul] at e; exact e.trans h
    · intro h; obtain ⟨x,_,e⟩ := exists_mem_eq_inf' univ_nonempty c
      refine ⟨Pi.single x 1,⟨fun z => by simp [Pi.single_apply]; split <;> norm_num, by simp⟩,?_⟩
      change m = c x at e; simpa [cost,Pi.single_apply] using e ▸ h
  have maximum b (hb : m ≤ b) : ∃ p ∈ S b, IsGreatest (I '' S b) (I p) := by
    obtain ⟨p,hp,top⟩ := (compact b).exists_isMaxOn ((feas b).mpr hb) ci.continuousOn
    exact ⟨p,hp,⟨⟨p,hp,rfl⟩,fun _ ⟨q,hq,h⟩ => h ▸ top hq⟩⟩
  have mix (a b : ℝ) (p q f : X → ℝ) :
      ∑ x, (a*p x+b*q x)*f x = a*(∑ x, p x*f x)+b*(∑ x, q x*f x) := by
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have conc : ConcaveOn ℝ (Ici m) C := by
    refine ⟨convex_Ici _,?_⟩; intro i hi j hj a b ha hb hab
    obtain ⟨p,hp,ep⟩ := maximum i hi
    obtain ⟨q,hq,eq⟩ := maximum j hj
    let u := a • p + b • q
    have hu : u ∈ S (a*i+b*j)  :=
      ⟨⟨fun x => add_nonneg (mul_nonneg ha (hp.1.1 x)) (mul_nonneg hb (hq.1.1 x)),by
      change ∑ x, (a*p x+b*q x) = 1
      rw [sum_add_distrib,← mul_sum,← mul_sum,hp.1.2,hq.1.2]; simpa using hab⟩,by
      change (∑ x, (a*p x+b*q x)*c x) ≤ _; rw [mix]
      exact add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)⟩
    have lin (y) : out u y = a*out p y+b*out q y := mix a b p q (fun x => W x y)
    have je (y) : a*negMulLog (out p y)+b*negMulLog (out q y) ≤ negMulLog (out u y) := by
      rw [lin]; apply concaveOn_negMulLog.2 _ _ ha hb hab
      · exact sum_nonneg fun x _ => mul_nonneg (hp.1.1 x) (hw _ _)
      · exact sum_nonneg fun x _ => mul_nonneg (hq.1.1 x) (hw _ _)
    have hh := sum_le_sum (s := univ) fun y _ => je y
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
    have ig : a*I p+b*I q ≤ I u := by dsimp only [I]; change _ ≤ _ - ∑ x, (a*p x+b*q x)*_
                                      rw [mix]; linarith
    have bdd := (compact (a*i+b*j)).image ci |>.bddAbove
    change a*C i+b*C j ≤ C (a*i+b*j)
    rw [show C i = I p from ep.csSup_eq,show C j = I q from eq.csSup_eq]
    exact ig.trans (le_csSup bdd ⟨u,hu,rfl⟩)
  refine ⟨?_,feas,fun b hb => ?_,?_,conc,?_⟩
  · intro p hp; dsimp only [out]; rw [sum_comm]; simp only [← mul_sum,wn,mul_one,hp.2]
  · obtain ⟨p,hp,top⟩ := maximum b hb; exact ⟨p,hp,top.csSup_eq⟩
  · intro i hi j hj h; obtain ⟨p,hp,top⟩ := maximum i hi
    rw [show C i = I p from top.csSup_eq]
    exact (le_csSup ((compact j).image ci).bddAbove ⟨p,⟨hp.1,hp.2.trans h⟩,rfl⟩)
  · simpa only [interior_Ici] using conc.continuousOn_interior

end InformationTheory
