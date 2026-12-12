/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private theorem splitBranches (h y : ℝ) (hy : h < y) (py : 0 < y) :
    let f := fun x : ℝ => binEntropy x+x*h; let z := exp h/(1+exp h)
    y<f z → ∃ l∈Ioo (0:ℝ) z,∃ r∈Ioo z 1,∀ x∈Ioo (0:ℝ) 1,f x=y ↔ x=l ∨ x=r := by
  intro f z best; have p := exp_pos h; have d : 0<1+exp h := by positivity
  have pz : 0<z := div_pos p d; have sz : z<1 := (div_lt_one d).mpr (by linarith only [p])
  have cont : Continuous f := binEntropy_continuous.add (continuous_id.mul continuous_const)
  have deriv x (px : 0<x) (sx : x<1) : deriv f x=log ((1-x)*exp h)-log x := by
    have de := (hasDerivAt_binEntropy px.ne' (ne_of_lt sx)).add ((hasDerivAt_id x).mul_const h)
    change deriv (binEntropy+fun y : ℝ => id y*h) x=_
    rw [de.deriv,log_mul (sub_pos.mpr sx).ne' p.ne',log_exp]; ring
  have up : StrictMonoOn f (Icc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; rw [deriv _ hx.1 (hx.2.trans sz)]; apply sub_pos.mpr
    have v := (lt_div_iff₀ d).mp hx.2
    apply strictMonoOn_log hx.1
    · exact mul_pos (sub_pos.mpr (hx.2.trans sz)) p
    · linarith only [v]
  have down : StrictAntiOn f (Icc z 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; rw [deriv _ (pz.trans hx.1) hx.2]; apply sub_neg.mpr
    apply strictMonoOn_log (mul_pos (sub_pos.mpr hx.2) p) (pz.trans hx.1)
    have v := (div_lt_iff₀ d).mp hx.1; linarith only [v]
  have f0 : f 0=0 := by simp [f]
  have f1 : f 1=h := by simp [f]
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc pz.le cont.continuousOn
    (show y∈Icc (f 0) (f z) by rw [f0]; exact ⟨py.le,best.le⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' sz.le cont.continuousOn
    (show y∈Icc (f 1) (f z) by rw [f1]; exact ⟨hy.le,best.le⟩)
  have ls : l<z := lt_of_le_of_ne hl.2 (by rintro rfl; exact best.ne el.symm)
  have sr : z<r := lt_of_le_of_ne hr.1 (by rintro rfl; exact best.ne er.symm)
  refine ⟨l,⟨lt_of_le_of_ne hl.1 (by rintro rfl; linarith only [el,f0,py]),ls⟩,
    r,⟨sr,lt_of_le_of_ne hr.2 (by rintro rfl; linarith only [er,f1,hy])⟩,fun x hx => ⟨?_,?_⟩⟩
  · intro same; rcases le_total x z with u|v
    · exact Or.inl (up.injOn ⟨hx.1.le,u⟩ hl (same.trans el.symm))
    · exact Or.inr (down.injOn ⟨v,hx.2.le⟩ hr (same.trans er.symm))
  · rintro (rfl|rfl) <;> assumption

/-- **Every strictly rising subpeak sequence of prefix entropies has one binary choice per step.**
Append one positive atom at a time to an ordered list. Write $u_i$ for the fraction of
the enlarged prefix mass carried by the old prefix. Its normalized entropy updates by
binary entropy plus $u_i$ times the old entropy. A prescribed strictly increasing chain
below each successive peak has two independent choices for every $u_i$. The normalized
prefix masses distinguish all those choices and hence distinguish the categorical laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses a finite probability space with positive
atom weights. The independent-branch inverse for prefix entropies is proved here. -/
theorem rising_prefix_entropy_branches (n : ℕ) (H : ℕ → ℝ) (start : H 0 = 0)
    (rise : ∀ i < n + 2, H i < H (i + 1)) :
    let step := fun h u => binEntropy u+u*h; let z := fun h => exp h/(1+exp h)
    let ent := fun (u : ℕ → ℝ) => Nat.rec (motive := fun _ => ℝ) 0 (fun i h => step h (u i))
    let mass := fun (u : ℕ → ℝ) => Nat.rec (motive := fun _ => ℝ) 1 (fun i s => s/u i)
    let good := fun (u : ℕ → ℝ) => ∀ i<n+2,u i∈Ioo (0:ℝ) 1
    let fit := fun u => good u ∧ ∀ i≤n+2,ent u i=H i
    (∀ i<n+2,H (i+1)<step (H i) (z (H i))) → ∃ l r : ℕ → ℝ,
      (∀ i<n+2,l i∈Ioo (0:ℝ) (z (H i)) ∧ r i∈Ioo (z (H i)) 1) ∧
      (∀ u,fit u ↔ ∀ i<n+2,u i=l i ∨ u i=r i) ∧
      ∀ u v,fit u → fit v → ((∀ i≤n+2,mass u i/mass u (n+2)=mass v i/mass v (n+2)) ↔
        ∀ i<n+2,u i=v i) := by
  classical
  intro step z ent mass good fit peak
  have nn i (hi : i≤n+2) : 0≤H i := by
    induction i with
    | zero => rw [start]
    | succ i ih => exact (ih (by omega)).trans (rise _ (by omega)).le
  have all i : ∃ l r : ℝ,i<n+2 → l∈Ioo (0:ℝ) (z (H i)) ∧ r∈Ioo (z (H i)) 1 ∧
      ∀ x∈Ioo (0:ℝ) 1,step (H i) x=H (i+1) ↔ x=l ∨ x=r := by
    by_cases h : i<n+2
    · have pos := lt_of_le_of_lt (nn i h.le) (rise _ h)
      obtain ⟨l,L,r,R,e⟩ := splitBranches _ _ (rise _ h) pos (peak _ h)
      exact ⟨l,r,fun _ => ⟨L,R,e⟩⟩
    · exact ⟨0,0,fun k => (h k).elim⟩
  choose l r ans using all
  have chooseGood u (recov : ∀ i<n+2,u i=l i ∨ u i=r i) : good u := by
    intro i hi; obtain ⟨left,right,_⟩ := ans i hi
    rcases recov _ hi with e|e <;> rw [e]
    · exact ⟨left.1,left.2.trans (right.1.trans right.2)⟩
    · exact ⟨(left.1.trans left.2).trans right.1,right.2⟩
  refine ⟨l,r,fun i hi => ⟨(ans i hi).1,(ans i hi).2.1⟩,?_,?_⟩
  · intro u; constructor
    · rintro ⟨g,h⟩ i hi; apply ((ans i hi).2.2 (u i) (g _ hi)).mp
      rw [←h i hi.le]; exact h (i+1) (by omega)
    · intro e; have g := chooseGood _ e; refine ⟨g,fun i hi => ?_⟩
      induction i with
      | zero => exact start.symm
      | succ i ih => change step (ent u i) (u i)=_; rw [ih (by omega)]
                     exact ((ans i (by omega)).2.2 _ (g _ (by omega))).mpr (e _ (by omega))
  · rintro u v ⟨gu,_⟩ ⟨gv,_⟩
    have pm f (gf : good f) i (hi : i≤n+2) : 0<mass f i := by
      induction i with
      | zero => exact one_pos
      | succ i ih => exact div_pos (ih (by omega)) (gf i (by omega)).1
    constructor
    · intro eq i hi; have a := eq i hi.le; have b := eq (i+1) (by omega)
      have pos := pm u gu i hi.le; have top := pm v gv (n+2) le_rfl
      have E := (div_eq_div_iff (pm u gu _ le_rfl).ne' top.ne').mp a
      have D := (div_eq_div_iff (pm u gu _ le_rfl).ne' top.ne').mp b
      change mass u i/u i*mass v (n+2)=mass v i/v i*mass u (n+2) at D
      field_simp [(gu i hi).1.ne',(gv i hi).1.ne'] at D
      apply mul_left_cancel₀ (mul_pos pos top).ne'; linear_combination u i*E-D
    · intro eq; have sz i (hi : i≤n+2) : mass u i=mass v i := by
                  induction i with
                  | zero => rfl
                  | succ i ih =>
                    change mass u i/u i=mass v i/v i; rw [ih (by omega),eq i (by omega)]
      intro i hi; rw [sz i hi,sz _ le_rfl]

end MathlibExt.Probability
