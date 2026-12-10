/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Module
import Mathlib.Order.Preorder.Finite

/-!
# Disjoint covering families of sections of a vector space

A section is a pair of nested subspaces. This file gives Crawley-Boevey's two criteria used in
constructing a direct-sum decomposition of a persistence module: the complements of a disjoint
covering family give an internal direct sum, and refining such a family with a disjoint strongly
covering family produces another disjoint covering family. Both results concern a single vector
space and require neither a persistence module nor a finite-dimensionality hypothesis.

## References

* W. Crawley-Boevey, *Decomposition of pointwise finite-dimensional persistence modules*,
  Journal of Algebra and Its Applications 14 (2015), article 1550066,
  [author's version, arXiv:1210.0819v3](https://arxiv.org/pdf/1210.0819v3), §6, pp. 5–6.
-/

@[expose] public section

open Set

namespace Submodule

variable {k M ι κ : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- **Section of a vector space.** A section of a vector space $M$ over a field $k$ is a pair
of subspaces $F^-\subseteq F^+\subseteq M$.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3), J. Algebra Appl. 14 (2015), §6, p. 5. -/
structure Section (k M : Type*) [Field k] [AddCommGroup M] [Module k M] where
  /-- The lower subspace of the section. -/
  lower : Submodule k M
  /-- The upper subspace of the section. -/
  upper : Submodule k M
  /-- The lower subspace is contained in the upper one. -/
  lower_le_upper : lower ≤ upper

namespace Section

variable (F : ι → Section k M) (G : κ → Section k M)

/-- **Disjoint family of sections.** A family of sections $(F_i^-,F_i^+)$ of a vector space is
called disjoint if, whenever $i\ne j$, one upper subspace lies in the other lower subspace:
either $F_i^+\subseteq F_j^-$ or $F_j^+\subseteq F_i^-$.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3), J. Algebra Appl. 14 (2015), §6, p. 5. -/
def Separated : Prop :=
  Pairwise fun i j ↦ (F i).upper ≤ (F j).lower ∨ (F j).upper ≤ (F i).lower

/-- **Covering by sections.** A family of sections $(F_i^-,F_i^+)$ covers a vector space $M$
if for each proper subspace $X$ of $M$ there is an index $i$ such that
$X+F_i^-\ne X+F_i^+$.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3), J. Algebra Appl. 14 (2015), §6, p. 5. -/
def Covers : Prop :=
  ∀ X : Submodule k M, X ≠ ⊤ → ∃ i, X ⊔ (F i).lower ≠ X ⊔ (F i).upper

/-- **Strong covering by sections.** A family of sections $(F_i^-,F_i^+)$ strongly covers a
vector space $M$ if, for any subspaces $Y,Z$ of $M$ with $Z\not\subseteq Y$, some index $i$
satisfies $Y+(F_i^-\cap Z)\ne Y+(F_i^+\cap Z)$.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3), J. Algebra Appl. 14 (2015), §6, p. 5. -/
def StronglyCovers : Prop := ∀ Y Z : Submodule k M, ¬ Z ≤ Y →
  ∃ i, Y ⊔ ((F i).lower ⊓ Z) ≠ Y ⊔ ((F i).upper ⊓ Z)

-- In a nonzero finite relation, take a term whose lower subspace is maximal among
-- the nonzero terms. Every other term then belongs to that lower subspace.
private lemma indep_complements (hsep : Separated F) (W : ι → Submodule k M)
    (hw : ∀ i, W i ≤ (F i).upper) (hd : ∀ i, Disjoint (W i) (F i).lower) : iSupIndep W := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  by_contra hne
  let t := s.filter fun j ↦ v j ≠ 0
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨m, hm, hmax⟩ := t.exists_maximalFor (fun j ↦ (F j).lower) ht
  obtain ⟨hms, hm0⟩ := Finset.mem_filter.mp hm
  have hothers : ∑ j ∈ s.erase m, v j ∈ (F m).lower := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨hjm, hjs⟩ := Finset.mem_erase.mp hj
    by_cases hzero : v j = 0
    · rw [hzero]
      exact Submodule.zero_mem _
    rcases hsep hjm with h | h
    · exact h (hw j (hv j hjs))
    · have hle := hmax (Finset.mem_filter.mpr ⟨hjs, hzero⟩) ((F m).lower_le_upper.trans h)
      have hin := hle (h (hw m (hv m hms)))
      exact (hm0 (Submodule.disjoint_def.mp (hd m) _ (hv m hms) hin)).elim
  rw [← s.add_sum_erase _ hms, add_eq_zero_iff_eq_neg] at hsum
  have hin : v m ∈ (F m).lower := hsum ▸ (F m).lower.neg_mem hothers
  exact hm0 (Submodule.disjoint_def.mp (hd m) _ (hv m hms) hin)

/-- **Direct sum from disjoint covering sections.** Let $(F_i^-,F_i^+)$ be a disjoint family
of sections covering a vector space $M$. For each $i$, let $W_i$ be a subspace with
$W_i\cap F_i^-=0$ and $W_i+F_i^-=F_i^+$. Then $M$ is the internal direct sum of the $W_i$:
the map adding the entries of a finitely supported family $w_i\in W_i$ is bijective.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3), J. Algebra Appl. 14 (2015), §6, Lemma 6.1, p. 5. -/
theorem isInternal_of_separated_covers [DecidableEq ι] (hsep : Separated F) (hc : Covers F)
    (W : ι → Submodule k M) (hd : ∀ i, Disjoint (W i) (F i).lower)
    (hs : ∀ i, W i ⊔ (F i).lower = (F i).upper) : DirectSum.IsInternal W := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact indep_complements F hsep W (fun i ↦ (hs i) ▸ le_sup_left) hd
  · by_contra h
    obtain ⟨i, hi⟩ := hc _ h
    apply hi
    rw [← hs i, ← sup_assoc, sup_eq_left.mpr (le_iSup W i)]

/-- **Refinement of a section by another section.** Given sections $F^-\subseteq F^+$ and
$G^-\subseteq G^+$ of the same vector space, the section obtained by refining $F$ by $G$ has
lower subspace $F^-+(G^-\cap F^+)$ and upper subspace $F^-+(G^+\cap F^+)$.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3), J. Algebra Appl. 14 (2015), §6, Lemma 6.2, p. 6. -/
def refineBy (f g : Section k M) : Section k M where
  lower := f.lower ⊔ (g.lower ⊓ f.upper)
  upper := f.lower ⊔ (g.upper ⊓ f.upper)
  lower_le_upper := sup_le_sup_left (inf_le_inf_right _ g.lower_le_upper) _

/-- **Refining disjoint covering sections.** Suppose $(F_i^-,F_i^+)$ is a disjoint family of
sections covering a vector space $M$, and $(G_j^-,G_j^+)$ is a disjoint family strongly
covering $M$. Then the sections indexed by all pairs $(i,j)$ with lower subspace
$F_i^-+(G_j^-\cap F_i^+)$ and upper subspace $F_i^-+(G_j^+\cap F_i^+)$ are disjoint
and cover $M$.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3), J. Algebra Appl. 14 (2015), §6, Lemma 6.2, p. 6. -/
theorem separated_covers_refinement (hF : Separated F) (hcF : Covers F)
    (hG : Separated G) (hcG : StronglyCovers G) :
    let H := fun (ij : ι × κ) ↦ refineBy (F ij.1) (G ij.2)
    Separated H ∧ Covers H := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    by_cases hij : i = j
    · subst j
      have hab : a ≠ b := fun e ↦ h (e ▸ rfl)
      rcases hG hab with h | h
      · exact Or.inl (sup_le_sup_left (inf_le_inf_right _ h) _)
      · exact Or.inr (sup_le_sup_left (inf_le_inf_right _ h) _)
    · rcases hF hij with h | h
      · exact Or.inl ((sup_le (F i).lower_le_upper inf_le_right).trans (h.trans le_sup_left))
      · exact Or.inr ((sup_le (F j).lower_le_upper inf_le_right).trans (h.trans le_sup_left))
  · intro X hX
    obtain ⟨i, hi⟩ := hcF X hX
    have h : ¬ (F i).upper ≤ X ⊔ (F i).lower := by
      intro he
      exact hi (le_antisymm (sup_le_sup_left (F i).lower_le_upper _) (sup_le le_sup_left he))
    obtain ⟨j, hj⟩ := hcG _ _ h
    exact ⟨(i, j), by simpa only [refineBy, sup_assoc] using hj⟩

end Section
end Submodule
