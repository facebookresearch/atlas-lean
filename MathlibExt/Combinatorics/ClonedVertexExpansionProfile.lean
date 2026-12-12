/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Neighborhood profiles after unequal vertex cloning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82; §4.5, Problem 4.7, p. 124. Vadhan considers expansion
at a prescribed input size. This result computes the exact support layers after a nonuniform
blow-up of the left vertices; it does not delete incidences or transfer a spectral bound.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ClonedVertexExpansionProfile
open Finset
variable {L X R : Type*} [Fintype X] [DecidableEq L] [DecidableEq R]

/-- **Pool of clones belonging to a set of types.** A clone carries exactly one type.
A finite pool counts all its copies separately; the attached neighborhood depends only on
the type. The number of copies is not required to be constant across types.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82; §4.5, Problem 4.7, p. 124. Vadhan defines
neighborhood expansion for finite graphs. The type projection here represents duplicating
vertices on just one side. -/
def pool (π : X → L) (T : Finset L) := univ.filter fun x ↦ π x ∈ T

/-- **All attainable sizes on a fixed type support.** Suppose every type has a clone.
To realize a specified support, a selection needs at least one copy of each of its types
and cannot exceed its clone pool. Every intermediate integer is attained without changing
the support. In particular a rare type cannot supply arbitrarily many points of a sample.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82; §4.5, Problem 4.7, p. 124. Vadhan distinguishes
exact-size from small-set expansion. This support interval makes the exact-size quantifier
explicit for nonuniform clone multiplicities. -/
theorem sizes (π : X → L) (onto : Function.Surjective π) (T : Finset L) (k : ℕ) :
    (∃ S : Finset X, S.image π=T ∧ S.card=k) ↔ T.card ≤ k ∧ k ≤ (pool π T).card := by
  classical
  constructor
  · rintro ⟨S,rfl,rfl⟩; refine ⟨card_image_le,card_le_card ?_⟩
    exact fun x hx ↦ mem_filter.mpr ⟨mem_univ x,mem_image_of_mem π hx⟩
  · rintro ⟨lo,hi⟩
    let f := Function.surjInv onto
    have inv : ∀ i,π (f i)=i := Function.rightInverse_surjInv onto
    have low : T.image f ⊆ pool π T := by
      intro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(inv i).symm ▸ hi⟩
    obtain ⟨S,h₁,h₂,sz⟩ := exists_subsuperset_card_eq low (card_image_le.trans lo) hi
    refine ⟨S,Subset.antisymm ?_ ?_,sz⟩
    · intro i hi; obtain ⟨x,hx,rfl⟩ := mem_image.mp hi; exact (mem_filter.mp (h₂ hx)).2
    · intro i hi; exact mem_image.mpr ⟨f i,h₁ (mem_image_of_mem f hi),inv i⟩

/-- **Exact neighborhood spectrum of a cloned graph.** With arbitrary neighborhoods
for the left types and at least one clone per type, a neighborhood of size $b$ occurs on
exactly $k$ selected clones iff some type support of feasible capacity has a neighborhood
of that size. Hence a uniform lower bound at that input size holds iff it holds on those
supports, even if their sizes differ. The empty selection and unreachable layers need no
separate conventions. This describes attainable values, not their frequencies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82; §4.5, Problem 4.7, p. 124. Problem 4.7 asks about a
graph on exact-size left sets. The finite support reduction below concerns cloned left vertices,
not a bipartite double cover or per-edge erasure model. -/
theorem spectrum (π : X → L) (onto : Function.Surjective π) (N : L → Finset R) (k : ℕ) :
    (∀ b,(∃ S : Finset X,S.card=k ∧ (S.biUnion (fun x ↦ N (π x))).card=b) ↔
      ∃ T : Finset L,T.card ≤ k ∧ k ≤ (pool π T).card ∧ (T.biUnion N).card=b) ∧
    (∀ b,(∀ S : Finset X,S.card=k → b ≤ (S.biUnion (fun x ↦ N (π x))).card) ↔
      ∀ T : Finset L,T.card ≤ k → k ≤ (pool π T).card → b ≤ (T.biUnion N).card) := by
  classical
  have small (S : Finset X) (sz : S.card=k) := (sizes π onto (S.image π) k).mp ⟨S,rfl,sz⟩
  constructor
  · intro b; constructor
    · rintro ⟨S,sz,nb⟩; exact ⟨S.image π,(small S sz).1,(small S sz).2,by rwa [image_biUnion]⟩
    · rintro ⟨T,h₁,h₂,nb⟩; obtain ⟨S,rfl,sz⟩ := (sizes π onto T k).mpr ⟨h₁,h₂⟩
      exact ⟨S,sz,by rwa [image_biUnion] at nb⟩
  · intro b; constructor
    · intro all T lo hi; obtain ⟨S,rfl,sz⟩ := (sizes π onto T k).mpr ⟨lo,hi⟩
      rw [image_biUnion]; exact all _ sz
    · intro all S sz; rw [← image_biUnion]; exact all _ (small S sz).1 (small S sz).2

end MathlibExt.Combinatorics.ClonedVertexExpansionProfile
