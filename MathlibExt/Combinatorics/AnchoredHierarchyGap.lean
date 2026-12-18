/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Calibrated contrasts for noisy shared-membership readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, Definition 3.21, p. 64. Vadhan tests joint hash evaluations on distinct inputs. The robust
laminar cluster certificate with unknown label offsets is local.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.AnchoredHierarchyGap
open Finset

private def hits {I : Type*} [DecidableEq I] (F : Finset (Finset I)) (i j : I) :=
  F.filter (fun S ↦ i∈S ∧ j∈S)

/-- **Anchored pair-score gaps certify hidden clusters without calibrating individual labels.**
Take a finite family of finite sets of labels whose intersecting members are nested,
with a strictly positive weight on each member. A pair of different labels scores the
total weight of sets containing both, plus an arbitrary offset for each label. Each
label also has an anchor score equal to its own offset plus a common unknown constant.
All pair and anchor readings have additive error at most $e$. A proposed cluster is a
finite set of at least two labels that leaves at least one label outside. Compare the
reading for each distinct inside pair $i,j$ with the reading for $i,k$ for every outside
$k$, subtracting the anchor of the second label in each reading. If all these gaps
exceed $4e$, the proposed set is truly a member. Every such proposed cluster that is a
member of weight greater than $8e$ passes. The ambient labels need not be ordered, and
neither a binary branching rule nor measured diagonal scores are required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, Definition 3.21, p. 64. Vadhan tests paired hash outputs on distinct inputs. The noisy
shared-membership criterion for an entire hierarchy is proved here. -/
theorem certify {I : Type*} [DecidableEq I] (F : Finset (Finset I)) (w : Finset I → ℝ)
    (nested : ∀ S ∈ F, ∀ T ∈ F, ∀ i ∈ S, i ∈ T → S ⊆ T ∨ T ⊆ S) (pos : ∀ S ∈ F, 0 < w S)
    (v a : I → ℝ) (g e : ℝ) (y : I → I → ℝ) (cal : ∀ i, |a i - (v i + g)| ≤ e)
    (obs : ∀ i j, i ≠ j → |y i j - (v i + v j + ∑ S ∈ F.filter (fun S ↦ i ∈ S ∧ j ∈ S), w S)| ≤ e)
    (C : Finset I) (many : 1 < C.card) (outside : ∃ k, k ∉ C) :
    let pass := ∀ i∈C,∀ j∈C,i≠j → ∀ k,k∉C → 4*e<(y i j-a j)-(y i k-a k)
    (pass → C∈F) ∧ (C∈F → 8*e<w C → pass) := by
  classical
  intro pass
  let H := fun i j ↦ ∑ S∈hits F i j,w S
  have gap (i j k : I) (ij : i≠j) (ik : i≠k) :
      |((y i j-a j)-(y i k-a k))-(H i j-H i k)|≤4*e := by
    have h : ∀ t,i≠t → |y i t-(v i+v t+H i t)|≤e := fun t h ↦ obs i t h
    rcases abs_le.mp (h j ij) with ⟨j₁,j₂⟩; rcases abs_le.mp (h k ik) with ⟨k₁,k₂⟩
    rcases abs_le.mp (cal j) with ⟨c₁,c₂⟩; rcases abs_le.mp (cal k) with ⟨d₁,d₂⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have sub (i j k) (S : Finset I) (sF : S∈F) (hi : i∈S) (hj : j∈S) (hk : k∉S) :
      H i k+w S≤H i j := by
    have hs : S∉hits F i k := fun h ↦ hk (mem_filter.mp h).2.2
    have inc : insert S (hits F i k)⊆hits F i j := by
      intro T ht; rcases mem_insert.mp ht with rfl|h
      · exact mem_filter.mpr ⟨sF,hi,hj⟩
      · obtain ⟨tF,it,kt⟩ := mem_filter.mp h
        rcases nested S sF T tF i hi it with left|right
        · exact mem_filter.mpr ⟨tF,it,left hj⟩
        · exact (hk (right kt)).elim
    have z := sum_le_sum_of_subset_of_nonneg inc (f := w) (fun T h _ ↦ (pos T (mem_filter.mp
        h).1).le)
    rwa [sum_insert hs,add_comm] at z
  constructor
  · intro accepted
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<C.card by omega)
    have available : (C.erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem hi]
      omega
    obtain ⟨j, jin, least⟩ := (C.erase i).exists_min_image (H i) available
    obtain ⟨ji,hj⟩ := mem_erase.mp jin
    have gt (k) (out : k∉C) : H i k<H i j := by
      have z := (abs_le.mp (gap i j k ji.symm (fun e ↦ out (e ▸ hi)))).2
      linarith only [z,accepted i hi j hj ji.symm k out]
    obtain ⟨k,out⟩ := outside
    have nh : (hits F i j).Nonempty := by
      by_contra! h; have z : H i j=0 := by simp [H,h]
      have hp : 0≤H i k := sum_nonneg (fun T m ↦ (pos T (mem_filter.mp m).1).le)
      linarith only [gt k out,z,hp]
    obtain ⟨S,sm,minS⟩ := (hits F i j).exists_min_image card nh
    obtain ⟨sF,is,js⟩ := mem_filter.mp sm
    have bottom (T) (ht : T∈hits F i j) : S⊆T := by
      obtain ⟨tF,it,_⟩ := mem_filter.mp ht
      rcases nested S sF T tF i is it with a|a
      · exact a
      · exact (eq_of_subset_of_card_le a (minS T ht)).symm.subset
    have eq : C=S := by
      ext x; constructor
      · intro hx; by_contra outS
        have ne : x≠i := fun eq ↦ outS (eq ▸ is)
        have z := least x (mem_erase.mpr ⟨ne,hx⟩)
        linarith only [z,sub i j x S sF is js outS,pos S sF]
      · intro xs; by_contra outC
        have inc : hits F i j⊆hits F i x := fun T m ↦ mem_filter.mpr ⟨(mem_filter.mp
            m).1,(mem_filter.mp m).2.1,bottom T m xs⟩
        have z := sum_le_sum_of_subset_of_nonneg inc (f := w) (fun T h _ ↦ (pos T
            (mem_filter.mp h).1).le)
        exact (not_le_of_gt (gt x outC)) z
    exact eq ▸ sF
  · intro cf heavy i hi j hj ij k out
    have z := (abs_le.mp (gap i j k ij (fun e ↦ out (e ▸ hi)))).1
    linarith only [z,heavy,sub i j k C cf hi hj out]

end MathlibExt.Combinatorics.AnchoredHierarchyGap
