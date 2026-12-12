/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

private lemma atom_slack {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    0 ≤ u-x-x*log u-negMulLog x ∧ (u-x-x*log u-negMulLog x=0 ↔ x=u) := by
  have e : u-x-x*log u-negMulLog x = x*((u/x-1)-log (u/x)) := by
    dsimp [negMulLog]; rw [log_div hu.ne' hx.ne']; field_simp; ring
  rw [e]; refine ⟨mul_nonneg hx.le (sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos hu hx))),⟨?_,?_⟩⟩
  · intro h; by_contra ne
    have d : u/x ≠ 1 := fun h => ne ((div_eq_one_iff_eq hx.ne').mp h).symm
    exact (mul_pos hx (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos hu hx) d))).ne' h
  · rintro rfl; simp [hx.ne']

/-- **The maximum-entropy law in coordinatewise probability intervals.**
Each symbol has its own positive lower probability and a possibly different upper bound.
If clipping a common positive level to these intervals produces masses summing to one,
those masses form the unique entropy maximizer. For any other feasible law the deficit
in nats is its KL divergence to the optimizer plus a nonnegative boundary penalty. The
penalty is zero when changes are confined to coordinates at the common level.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.7, p. 175 (entropy under a Hamming-weight constraint).
Proved here: the interval-constrained law and its entropy deficit.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem clamped_entropy_projection {X : Type*} [Fintype X] (l h : X → ℝ) (t : ℝ)
    (ht : 0 < t) (hl : ∀ i, 0 < l i) (lh : ∀ i, l i ≤ h i)
    (norm : (∑ i, max (l i) (min (h i) t)) = 1) :
    let u := fun i => max (l i) (min (h i) t)
    let E := fun q : X → ℝ => ∑ i, negMulLog (q i)
    let ok := fun q : X → ℝ => (∀ i, q i ∈ Set.Icc (l i) (h i)) ∧ (∑ i,q i)=1
    IsGreatest {z | ∃ q, ok q ∧ E q=z} (E u) ∧ ∀ q, ok q →
      E u-E q = (∑ i,q i*log (q i/u i)) + ∑ i,(q i-u i)*log (u i/t) ∧
      (∀ i, 0 ≤ (q i-u i)*log (u i/t)) ∧ (E q=E u ↔ q=u) := by
  intro u E ok
  have uok : ok u := ⟨fun i => ⟨le_max_left _ _,max_le (lh i) (min_le_left _ _)⟩,norm⟩
  have up i := (hl i).trans_le (uok.1 i).1
  have cert (q : X → ℝ) (hh : ok q) :
      (∀ i, 0 ≤ (q i-u i)*log (u i/t)) ∧
      E u-E q = (∑ i,(u i-q i-q i*log (u i)-negMulLog (q i))) + ∑ i,(q i-u i)*log (u i/t) := by
    constructor
    · intro i; by_cases low : t ≤ l i
      · have e : u i=l i := max_eq_left ((min_le_right _ _).trans low)
        rw [e]; exact mul_nonneg (sub_nonneg.mpr (hh.1 i).1) (log_nonneg ((one_le_div ht).mpr low))
      · by_cases high : h i ≤ t
        · have e : u i=h i := by dsimp only [u]; rw [min_eq_left high,max_eq_right (lh i)]
          rw [e]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hh.1 i).2)
            (log_nonpos (div_pos ((hl i).trans_le (lh i)) ht).le ((div_le_one ht).mpr high))
        · have e : u i=t := by
            dsimp only [u]; rw [min_eq_right (le_of_not_ge high),max_eq_right (le_of_not_ge low)]
          simp [e,ht.ne']
    · have atom i : (u i-q i-q i*log (u i)-negMulLog (q i))+(q i-u i)*log (u i/t) =
          negMulLog (u i)-negMulLog (q i)+(1+log t)*(u i-q i) := by
        rw [log_div (up i).ne' ht.ne']; unfold negMulLog; ring
      rw [←sum_add_distrib]; simp_rw [atom]
      rw [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_sub_distrib,
        uok.2,hh.2,sub_self,mul_zero,add_zero]
  have opt (q : X → ℝ) (hh : ok q) : E q ≤ E u ∧ (E q=E u ↔ q=u) := by
    obtain ⟨pen,id⟩ := cert q hh
    have d i := atom_slack ((hl i).trans_le (hh.1 i).1) (up i)
    have nn := sum_nonneg (s:=univ) fun i _ => (d i).1
    have pp := sum_nonneg (s:=univ) fun i _ => pen i
    refine ⟨by linarith only [id,nn,pp],⟨?_,fun e => e ▸ rfl⟩⟩
    intro e
    have z : (∑ i,(u i-q i-q i*log (u i)-negMulLog (q i)))=0 := by linarith only [e,id,nn,pp]
    funext i
    exact (d i).2.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => (d j).1)).mp z i (mem_univ _))
  refine ⟨⟨⟨u,uok,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨q,hh,rfl⟩; exact (opt q hh).1
  · intro q hh; obtain ⟨pen,id⟩ := cert q hh; refine ⟨?_,pen,(opt q hh).2⟩
    rw [id]; congr 1
    have atom i : u i-q i-q i*log (u i)-negMulLog (q i) = q i*log (q i/u i)+(u i-q i) := by
      rw [log_div ((hl i).trans_le (hh.1 i).1).ne' (up i).ne']; unfold negMulLog; ring
    simp_rw [atom]; rw [sum_add_distrib,sum_sub_distrib,norm,hh.2,sub_self,add_zero]

end InformationTheory
