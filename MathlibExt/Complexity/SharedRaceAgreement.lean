/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset MeasureTheory Real
open scoped BigOperators

/-- **Maximal shared-clock agreement requires only extreme likelihood ratios.**
Two positive categorical laws reuse independent unit exponential clocks, each label
dividing its clock by its own mass in each race. Given clock $i$ at time $t$, joint
victory requires each competitor's clock to exceed $t\max(p_j/p_i,q_j/q_i)$.
Including the clock density gives the diagonal probability $D_i$ below.
The total agreement reaches $\sum_i\min(p_i,q_i)$ exactly when every ratio $p_i/q_i$
is a global minimum or maximum. Three different ratio levels thus force a strict loss.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, asks to show that total variation between
densities on $\mathbb{F}_2^n$ is half their $L^1$ distance. The agreement criterion for two races
driven by the same exponential clocks is proved here. -/
theorem shared_race_agreement {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (up : (∑ i, p i) = 1) (uq : (∑ i, q i) = 1) :
    let L := fun i j => max (p j/p i) (q j/q i)
    let D := fun i => ∫ t : ℝ in Set.Ioi 0, ∏ j,exp (-(L i j)*t)
    (∀ i,D i=1/(∑ j,L i j) ∧ D i≤min (p i) (q i)) ∧
      ((∑ i,D i)=(∑ i,min (p i) (q i)) ↔ ∀ i,
        (∀ j,p i/q i≤p j/q j) ∨ (∀ j,p j/q j≤p i/q i)) := by
  classical
  intro L D
  have rate (u : I → ℝ) (unit : (∑ i,u i)=1) i : (∑ j,u j/u i)=1/u i := by rw [←sum_div,unit]
  have one i : 1/p i≤∑ j,L i j := by rw [←rate p up]; exact sum_le_sum (fun j _ => le_max_left ..)
  have two i : 1/q i≤∑ j,L i j := by rw [←rate q uq]; exact sum_le_sum (fun j _ => le_max_right ..)
  have pos i : 0<∑ j,L i j := (one_div_pos.mpr (hp _)).trans_le (one i)
  have prob i : D i=1/(∑ j,L i j) := by
    dsimp only [D]; simp_rw [←exp_sum,←sum_mul,sum_neg_distrib]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (pos i))]; simp
  have bd i : D i≤min (p i) (q i) := by
    rw [prob]; apply le_min
    · apply (div_le_iff₀ (pos i)).mpr; linarith only [(div_le_iff₀ (hp i)).mp (one i)]
    · apply (div_le_iff₀ (pos i)).mpr; linarith only [(div_le_iff₀ (hq i)).mp (two i)]
  have same i (u : I → ℝ) (pu : 0<u i) (unit : (∑ j,u j)=1) (le : ∀ j,u j/u i≤L i j) :
      D i=u i ↔ ∀ j,L i j=u j/u i := by
    rw [prob,div_eq_iff (pos i).ne']; constructor
    · intro h; have eq : (∑ j,u j/u i)=∑ j,L i j := by
        rw [rate u unit]; exact (div_eq_iff pu.ne').mpr (by linarith only [h])
      exact fun j => ((sum_eq_sum_iff_of_le (fun j _ => le j)).mp eq j (mem_univ j)).symm
    · intro h; simp_rw [h,rate u unit]; field_simp [pu.ne']
  have cross i j : q j/q i≤p j/p i ↔ p i/q i≤p j/q j := by
    rw [div_le_div_iff₀ (hq i) (hp i),div_le_div_iff₀ (hq i) (hq j)]
    constructor <;> intro h <;> linarith only [h]
  have rev i j : p j/p i≤q j/q i ↔ p j/q j≤p i/q i := by
    rw [div_le_div_iff₀ (hp i) (hq i),div_le_div_iff₀ (hq j) (hq i)]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨fun i => ⟨prob i,bd i⟩,?_⟩
  rw [sum_eq_sum_iff_of_le (fun i _ => bd i)]; simp only [mem_univ,true_implies]
  apply forall_congr'; intro i
  have lr := same i p (hp i) up (fun j => le_max_left ..)
  have hr := same i q (hq i) uq (fun j => le_max_right ..)
  dsimp only [L] at lr hr; simp only [max_eq_left_iff,cross] at lr
  simp only [max_eq_right_iff,rev] at hr
  rw [←lr,←hr]; constructor
  · intro h; rcases le_total (p i) (q i) with a|b
    · exact Or.inl (h.trans (min_eq_left a))
    · exact Or.inr (h.trans (min_eq_right b))
  · rintro (a|b); · exact le_antisymm (bd i) (a.symm ▸ min_le_left ..)
    exact le_antisymm (bd i) (b.symm ▸ min_le_right ..)

end MathlibExt.Probability
