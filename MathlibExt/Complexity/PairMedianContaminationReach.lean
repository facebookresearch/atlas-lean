/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem splitAtom {I : Type*} [Fintype I] [Nonempty I] (p y : I → ℝ)
    (a b : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) (cover : (∑ i, p i) ≤ a + b) :
    ∃ z,(∑ i,if y i<z then p i else 0)≤a ∧ (∑ i,if z<y i then p i else 0)≤b := by
  classical
  let S := Finset.univ.image y; have ns : S.Nonempty := Finset.univ_nonempty.image _
  let F := fun z => ∑ i,if y i≤z then p i else 0
  let M := S.max' ns; have le i : y i≤M := le_max' _ _ (mem_image_of_mem _ (Finset.mem_univ _))
  let V := S.filter fun z => (∑ i,p i)-b≤F z
  have many : V.Nonempty := by
    refine ⟨M,mem_filter.mpr ⟨max'_mem _ _,?_⟩⟩; dsimp only [F]
    simp_rw [ite_eq_left (le _)]; linarith
  let z := V.min' many; have vz := mem_filter.mp (min'_mem V many)
  refine ⟨z,?_,?_⟩
  · let A := S.filter fun w => w<z
    by_cases ha : A.Nonempty
    · let t := A.max' ha; obtain ⟨ts,tz⟩ := mem_filter.mp (max'_mem A ha)
      have e i : y i<z ↔ y i≤t :=
        ⟨fun l => le_max' A (y i) (mem_filter.mpr ⟨mem_image_of_mem y (Finset.mem_univ i),l⟩),
          fun l => l.trans_lt tz⟩
      have small : F t<(∑ i,p i)-b := by
        by_contra! large; have h := min'_le V t (mem_filter.mpr ⟨ts,large⟩); exact tz.not_ge h
      simp only [e]; change F t≤a; linarith only [small,cover]
    · have e i : ¬y i<z := fun l =>
        ha ⟨y i,mem_filter.mpr ⟨mem_image_of_mem _ (Finset.mem_univ _),l⟩⟩
      simp_rw [ite_eq_right (e _),sum_const_zero]; exact pa
  · have e i : (if y i≤z then p i else 0)+(if z<y i then p i else 0)=p i := by
      by_cases h : y i≤z
      · simp [h,not_lt.mpr h]
      · simp [h,lt_of_not_ge h]
    have v := sum_congr (s₁ := univ) rfl (fun i _ => e i); rw [sum_add_distrib] at v
    change F z+_= _ at v; linarith only [v,vz.2]

/-- **Reachable pair-average medians under a contaminating atom.**
Contaminate a finite nominal law by a single point of mass $e\in(0,1)$, then take
the average of two independent draws. A real $t$ is a median for some choice of the
contaminant exactly when each strict nominal pair tail at $t$, scaled by $(1-e)^2$,
is at most one half. The set of attainable medians is the whole line precisely when
$(1-e)^2\le1/2$. Both claims include ties and the equality case of the threshold.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about distances between cube probability
densities. The exact attainable medians of two-draw averages under point contamination is proved
here. -/
theorem pair_median_contamination_reach {I : Type*} [Fintype I] [Nonempty I] (p y : I → ℝ)
    (pp : ∀ i, 0 < p i) (unit : (∑ i, p i) = 1) (e : ℝ) (pe : e ∈ Set.Ioo 0 1) :
    let c := (1-e)^2; let w : Option I → ℝ := fun i => i.elim (e^2) (fun j => 2*e*(1-e)*p j)
    let L := fun t => c*∑ i,∑ j,if y i+y j<2*t then p i*p j else 0
    let U := fun t => c*∑ i,∑ j,if 2*t<y i+y j then p i*p j else 0
    let z := fun t (i : Option I) => i.elim t (fun j => 2*t-y j)
    let med := fun h t => L t+(∑ i,if h<z t i then w i else 0)≤1/2 ∧
      U t+(∑ i,if z t i<h then w i else 0)≤1/2
    (∀ t,(∃ h,med h t) ↔ L t≤1/2 ∧ U t≤1/2) ∧ ((∀ t,∃ h,med h t) ↔ c≤1/2) := by
  classical
  intro c w L U z med
  have pc : 0<c := sq_pos_of_pos (sub_pos.mpr pe.2)
  have nw (i : Option I) : 0≤w i := by
    cases i with
    | none => exact sq_nonneg _
    | some i => exact (mul_pos (mul_pos (mul_pos (by norm_num) pe.1) (sub_pos.mpr pe.2)) (pp i)).le
  have total : (∑ i,w i)=1-c := by
    rw [Fintype.sum_option]; dsimp only [w,Option.elim]
    rw [←mul_sum,unit]; dsimp only [c]; ring
  have norm : (∑ i,∑ j,p i*p j)=1 := by simp_rw [←mul_sum,unit,mul_one,unit]
  have together t : L t+U t≤c := by
    dsimp only [L,U]; rw [←mul_add,←sum_add_distrib]; nth_rewrite 2 [←mul_one c]
    apply mul_le_mul_of_nonneg_left _ pc.le
    rw [←norm]; apply sum_le_sum; intro i _; rw [←sum_add_distrib]; apply sum_le_sum; intro j _
    split_ifs <;> linarith [mul_nonneg (pp i).le (pp j).le]
  have band t : (∃ h,med h t) ↔ L t≤1/2 ∧ U t≤1/2 := by
    constructor
    · rintro ⟨h,a,b⟩
      have nl : 0≤∑ i,(if h<z t i then w i else 0) :=
        sum_nonneg (fun i _ => by split_ifs <;> first | exact nw i | exact le_rfl)
      have nu : 0≤∑ i,(if z t i<h then w i else 0) :=
        sum_nonneg (fun i _ => by split_ifs <;> first | exact nw i | exact le_rfl)
      exact ⟨by linarith only [nl,a],by linarith only [nu,b]⟩
    · rintro ⟨a,b⟩; obtain ⟨h,below,above⟩ := splitAtom w (z t) (1/2-U t) (1/2-L t)
        (sub_nonneg.mpr b) (sub_nonneg.mpr a) (by linarith only [total,together t])
      exact ⟨h,by linarith only [above],by linarith only [below]⟩
  refine ⟨band,⟨?_,?_⟩⟩
  · intro all; let S := Finset.univ.image y; have ns : S.Nonempty := Finset.univ_nonempty.image _
    let m := S.max' ns; have le i : y i≤m := le_max' _ _ (mem_image_of_mem _ (Finset.mem_univ _))
    have h := ((band _).mp (all (m+1))).1; dsimp only [L] at h
    have less i j : y i+y j<2*(m+1) := by linarith only [le i,le j]
    simp_rw [ite_eq_left (less _ _)] at h
    rwa [norm,mul_one] at h
  · intro small t; apply (band _).mpr; have sum := together t
    have non (f : I → I → Prop) [DecidableRel f] : 0≤c*∑ i,∑ j,if f i j then p i*p j else 0 :=
      mul_nonneg pc.le (sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
        ite_nonneg (mul_nonneg (pp i).le (pp j).le) le_rfl)))
    dsimp only [L,U] at sum ⊢
    constructor <;> linarith only [sum,small,non (fun i j => y i+y j<2*t),
      non (fun i j => 2*t<y i+y j)]

end MathlibExt.Probability
