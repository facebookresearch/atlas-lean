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

/-- **Opposite geometric blurs leave precisely a two-step ambiguity.**
A finite histogram is smeared along a permutation and its inverse, continuing after each
move with the same unknown probability in $(0,1)$. Suppose both reports fit one positive
source. Unequal reports identify both the continuation chance and every source mass.
If the reports agree, the histogram is unchanged by two moves. Every continuation
chance strictly below one and every neighboring mass ratio then fits exactly one law.
This includes nonconstant alternating histograms on even cycles.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.24, p. 30, introduces convolution on the binary cube. The
inverse for a pair of oppositely directed geometric filters on a finite permutation is proved
here. -/
theorem opposite_geometric_blur {I : Type*} [Fintype I] (e : I ≃ I) (f b : I → ℝ)
    (pos : ∀ i, 0 < f i) (unit : ∑ i, f i = 1) (r : ℝ) (p : I → ℝ) :
    let src := fun t i => (f i-t*f (e.symm i))/(1-t)
    let fit := fun t (u : I → ℝ) => t∈Ioo (0:ℝ) 1 ∧ (∀ i,0<u i) ∧ (∑ i,u i)=1 ∧
      (∀ i,f i=(1-t)*u i+t*f (e.symm i)) ∧ ∀ i,b i=(1-t)*u i+t*b (e i)
    fit r p → (f≠b → ∀ t u,fit t u ↔ t=r ∧ u=p) ∧
      (f=b ↔ ∀ i,f (e.symm i)=b (e i)) ∧ (f=b →
        (∀ i,f (e (e i))=f i) ∧ ∀ t u,fit t u ↔ t∈Ioo (0:ℝ) 1 ∧
          (∀ i,t<f i/f (e.symm i)) ∧ u=src t) := by
  intro src fit given
  have back t u (ok : fit t u) : u=src t := by
    funext i; apply (eq_div_iff (sub_pos.mpr ok.1.2).ne').mpr; linarith only [ok.2.2.2.1 i]
  have sub t u (ok : fit t u) i : f i-b i=t*(f (e.symm i)-b (e i)) := by
    linarith only [ok.2.2.2.1 i,ok.2.2.2.2 i]
  have same : f=b ↔ ∀ i,f (e.symm i)=b (e i) := by
    constructor
    · intro eq i; apply mul_left_cancel₀ given.1.1.ne'
      have z := sub _ _ given i; rw [congrFun eq i] at z; linarith only [z]
    · intro eq; funext i; have z := sub _ _ given i; rw [eq,sub_self,mul_zero] at z
      exact sub_eq_zero.mp z
  refine ⟨fun diff t u => ⟨?_,?_⟩,same,fun eq => ⟨?_,?_⟩⟩
  · intro ok; obtain ⟨i,ne⟩ : ∃ i,f (e.symm i)≠b (e i) := by
      by_contra! h; exact diff (same.mpr h)
    have rt : t=r :=
      mul_right_cancel₀ (sub_ne_zero.mpr ne) ((sub _ _ ok i).symm.trans (sub _ _ given i))
    exact ⟨rt,(back _ _ ok).trans (rt ▸ (back _ _ given).symm)⟩
  · rintro ⟨rfl,rfl⟩; exact given
  · intro i; have q := same.mp eq (e i); rw [e.symm_apply_apply,←eq] at q; exact q.symm
  · intro t u; constructor
    · intro ok; refine ⟨ok.1,fun i => (lt_div_iff₀ (pos _)).mpr ?_,back t u ok⟩
      have z := ok.2.2.2.1 i; linarith only [z,mul_pos (sub_pos.mpr ok.1.2) (ok.2.1 i)]
    · rintro ⟨box,lt,rfl⟩; have den := sub_pos.mpr box.2
      have forward i : f i=(1-t)*src t i+t*f (e.symm i) := by
        dsimp only [src]; field_simp [den.ne']; ring
      refine ⟨box,fun i => div_pos (sub_pos.mpr ((lt_div_iff₀ (pos _)).mp (lt i))) den,
        ?_,forward,?_⟩
      · dsimp only [src]; rw [←sum_div,sum_sub_distrib,←mul_sum,unit,e.symm.sum_comp f,unit]
        field_simp [den.ne']
      · intro i; have v := forward i; rw [same.mp eq i,congrFun eq i] at v; exact v

end MathlibExt.Probability
