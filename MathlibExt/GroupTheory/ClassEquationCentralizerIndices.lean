/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import Mathlib.GroupTheory.Index

/-!
# The class equation in terms of centralizer indices

For a finite group `G` and a set `R` of representatives of its conjugacy classes, the conjugacy
classes of the elements of `R` partition `G`, and the class of `x` has `[G : C_G(x)]` elements
(`Subgroup.index_centralizer_eq_ncard`). The representatives in the center are the central
elements, each with centralizer `G`.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Proposition 4.12.
-/

namespace MetaMathlibExt

open BurnsidePaqb

/-- The index of the centralizer of `x` is the size of the conjugacy class of `x`. -/
private theorem index_centralizer_eq_card_conjClass {G : Type*} [Group G] [Fintype G] (x : G) :
    (Subgroup.centralizer {x}).index = (conjClass x).card := by
  rw [Subgroup.index_centralizer_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext h
  rw [Finset.mem_coe, mem_conjClass_iff]
  exact isConj_comm

@[expose] public section

open Classical in
/-- **The class equation in terms of centralizer indices.** For a finite group $G$, choose a set
$R$ consisting of exactly one representative from each conjugacy class. Write $R_{\mathrm{nc}}$ for
the representatives outside the center $Z(G)$, and $C_G(x)$ for the centralizer of $x$. The two
forms of the class equation are
$|G| = \sum_{x \in R} [G : C_G(x)] = |Z(G)| + \sum_{x \in R_{\mathrm{nc}}} [G : C_G(x)]$.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025),
<https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 4, Proposition 4.12, equations
(21)–(22), p. 62. -/
public theorem card_eq_sum_index_centralizer {G : Type*} [Group G] [Fintype G] (R : Finset G)
    (hR : ∀ g : G, ∃! r, r ∈ R ∧ r ∈ conjClass g) :
    Fintype.card G = ∑ r ∈ R, (Subgroup.centralizer {r}).index ∧
      Fintype.card G = Nat.card (Subgroup.center G) +
        ∑ r ∈ R with r ∉ Subgroup.center G, (Subgroup.centralizer {r}).index := by
  have hcover : R.biUnion conjClass = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    obtain ⟨r, ⟨hr, hrx⟩, -⟩ := hR x
    exact Finset.mem_biUnion.mpr ⟨r, hr, mem_conjClass_iff.mpr (mem_conjClass_iff.mp hrx).symm⟩
  have hdisj : (R : Set G).PairwiseDisjoint conjClass := by
    intro r₁ hr₁ r₂ hr₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    obtain ⟨r, -, huniq⟩ := hR x
    have h₁ := huniq r₁ ⟨hr₁, mem_conjClass_iff.mpr (mem_conjClass_iff.mp hx₁).symm⟩
    have h₂ := huniq r₂ ⟨hr₂, mem_conjClass_iff.mpr (mem_conjClass_iff.mp hx₂).symm⟩
    rw [h₁, h₂]
  have hsum : Fintype.card G = ∑ r ∈ R, (Subgroup.centralizer {r}).index := by
    rw [← Finset.card_univ, ← hcover, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun r _ => (index_centralizer_eq_card_conjClass r).symm
  refine ⟨hsum, ?_⟩
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not R (· ∈ Subgroup.center G)]
  congr 1
  have hone : ∀ r ∈ R.filter (· ∈ Subgroup.center G), (Subgroup.centralizer {r}).index = 1 := by
    intro r hr
    rw [(Subgroup.centralizer_eq_top_iff_subset).mpr
      (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hr).2), Subgroup.index_top]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one,
    show Nat.card (Subgroup.center G) = ((Subgroup.center G : Set G)).toFinset.card from
      Nat.card_eq_card_toFinset _]
  congr 1
  ext z
  simp only [Finset.mem_filter, Set.mem_toFinset, SetLike.mem_coe]
  refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
  obtain ⟨r, ⟨hr, hrz⟩, -⟩ := hR z
  obtain ⟨c, hc⟩ := isConj_iff.mp (mem_conjClass_iff.mp hrz)
  have hcomm : z * c = c * z := (Subgroup.mem_center_iff.mp hz c).symm
  have : r = z := by
    calc r = c⁻¹ * (c * r * c⁻¹) * c := by group
      _ = c⁻¹ * (z * c) := by rw [hc, mul_assoc]
      _ = z := by rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
  exact this ▸ hr

end

end MetaMathlibExt
