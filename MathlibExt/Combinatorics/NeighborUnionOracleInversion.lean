/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Reconstructing right-neighborhood multiplicities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3, p. 82; §4.5, Problem 4.10(1), p. 126. Vadhan defines vertex expansion
using neighborhood cardinalities. The identification theorem given all labeled subset queries is
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.NeighborUnionOracleInversion
open Finset
variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R]

/-- **Labeled subset coverage.** Each right vertex has a specified set of left
neighbors. A query is a set of left vertices and reports how many right vertices have
at least one neighbor in that query, without revealing their identities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3, p. 82; §4.5, Problem 4.10(1), p. 126. Vadhan defines vertex expansion by
the sizes of neighborhoods of left subsets. Here every labeled subset is available as a query. -/
def cover (P : R → Finset L) (S : Finset L) := #{r | ¬Disjoint (P r) S}

/-- **Right signature multiplicity.** Count right vertices with exactly the given
left neighbor set. In particular the empty signature counts the isolated right vertices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3, p. 82; §4.5, Problem 4.10(1), p. 126. The source discusses neighborhood
size and unique neighbors. The signature histogram here concerns the entire left neighborhood of
each right vertex. -/
def hist (P : R → Finset L) (S : Finset L) := #{r | P r=S}

private theorem total {V : Type*} [Fintype V] (M : V → Finset L) (S : Finset L) :
    cover M Sᶜ+(∑ T ∈ S.powerset,hist M T)=Fintype.card V := by
  have eq : (∑ T ∈ S.powerset,hist M T)=#{v | M v ⊆ S} := by
    dsimp [hist]; simp_rw [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro v _
    simp [eq_comm]
  rw [eq]; dsimp [cover]
  have part := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v ↦ M v ⊆ S)
  have rel v : ¬Disjoint (M v) Sᶜ ↔ ¬M v ⊆ S := by
    have e : Disjoint (M v) Sᶜ ↔ M v ⊆ S := by
      rw [disjoint_left]; simp only [mem_compl,not_not]; rfl
    rw [e]
  simpa only [rel,card_univ,add_comm] using part
private theorem recov {V : Type*} [Fintype V] (M : V → Finset L) (S : Finset L) :
    hist M S=Fintype.card V-cover M Sᶜ-∑ T ∈ S.ssubsets,hist M T := by
  have split := sum_erase_add S.powerset (hist M) (mem_powerset.mpr (show S ⊆ S from fun _ h ↦ h))
  change (∑ T ∈ S.ssubsets,hist M T)+hist M S=(∑ T ∈ S.powerset,hist M T) at split
  have h := total M S; rw [← split] at h; omega

/-- **The full coverage oracle determines every signature count.** With finite
labeled left vertices and a known number of right vertices, the mass of a signature
is the total right count minus coverage of its complement and minus multiplicities of
all its proper subsets. Two incidence tables on equally large right sides have identical
answers to every labeled query exactly when all right signature multiplicities agree.
Without the right side size, adding isolated vertices would leave all coverage values unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.3, p. 82; §4.5, Problem 4.10(1), p. 126. Vadhan defines expansion using
neighborhood cardinalities. This exact reconstruction from the full query table is proved here.
-/
theorem recover {U : Type*} [Fintype U] (P : R → Finset L) (Q : U → Finset L)
    (same : Fintype.card R = Fintype.card U) :
    (∀ S,hist P S=Fintype.card R-cover P Sᶜ-∑ T ∈ S.ssubsets,hist P T) ∧
      ((∀ S,cover P S=cover Q S) ↔ ∀ S,hist P S=hist Q S) := by
  classical
  refine ⟨recov P,⟨?_,?_⟩⟩
  · intro oracle S; refine Finset.strongInductionOn S ?_
    intro S ih; rw [recov P S,recov Q S,same,oracle]; congr 1
    exact sum_congr rfl (fun T ht ↦ ih T (mem_ssubsets.mp ht))
  · intro eq S; have a := total P Sᶜ; have b := total Q Sᶜ
    simp only [compl_compl] at a b; simp_rw [eq] at a; omega

end MathlibExt.Combinatorics.NeighborUnionOracleInversion
