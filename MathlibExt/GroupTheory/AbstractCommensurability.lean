/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Commensurability of abstract groups

The groups may have different carrier types and universes. Ordinary commensurability asks for
isomorphic finite-index subgroups, while weak commensurability allows first quotienting those
subgroups by finite normal subgroups.

## References

* Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
  2022, version of July 29, 2022, Definition 4.4.6,
  https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Commensurable groups.** Groups `G` and `H` are commensurable when they have finite-index
subgroups `A ≤ G` and `B ≤ H` with `A ≃* B`. The subgroups need not be normal or proper, and the
groups need not share an ambient group or a universe. This is distinct from
`Subgroup.Commensurable`, the relative-index relation for two subgroups of one ambient group.
See Löh, *Geometric Group Theory* (2022), Definition 4.4.6. -/
def GroupCommensurable (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (A : Subgroup G) (B : Subgroup H), A.FiniteIndex ∧ B.FiniteIndex ∧ Nonempty (A ≃* B)

/-- **Weakly commensurable groups.** Groups `G` and `H` are weakly commensurable when they have
finite-index subgroups `A ≤ G` and `B ≤ H` and finite subgroups `N` normal in `A` and `M` normal
in `B` with `A ⧸ N ≃* B ⧸ M`. The kernels may be trivial, and normality is required in `A` and
`B`, not in `G` and `H`. No common ambient group or universe is required.
See Löh, *Geometric Group Theory* (2022), Definition 4.4.6. -/
def GroupWeaklyCommensurable (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (A : Subgroup G) (B : Subgroup H), A.FiniteIndex ∧ B.FiniteIndex ∧
    ∃ (N : Subgroup A) (M : Subgroup B) (_ : N.Normal) (_ : M.Normal),
      Finite N ∧ Finite M ∧ Nonempty ((A ⧸ N) ≃* (B ⧸ M))

variable {G H : Type*} [Group G] [Group H]

/-- **Commensurability from isomorphic finite-index subgroups.** A multiplicative equivalence
between finite-index subgroups of `G` and `H` witnesses commensurability of the abstract groups. -/
theorem groupCommensurable_of_finiteIndex {A : Subgroup G} {B : Subgroup H}
    [A.FiniteIndex] [B.FiniteIndex] (e : A ≃* B) : GroupCommensurable G H :=
  ⟨A, B, inferInstance, inferInstance, ⟨e⟩⟩

/-- **Weak commensurability from isomorphic quotients.** A multiplicative equivalence between
quotients of finite-index subgroups by finite normal subgroups witnesses weak commensurability
of their ambient groups. -/
theorem groupWeaklyCommensurable_of_finiteIndex {A : Subgroup G} {B : Subgroup H}
    [A.FiniteIndex] [B.FiniteIndex] {N : Subgroup A} {M : Subgroup B}
    [N.Normal] [M.Normal] [Finite N] [Finite M] (e : (A ⧸ N) ≃* (B ⧸ M)) :
    GroupWeaklyCommensurable G H :=
  ⟨A, B, inferInstance, inferInstance, N, M, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨e⟩⟩

/-- **Commensurability implies weak commensurability.** Quotienting the isomorphic finite-index
subgroups by their trivial subgroups leaves them isomorphic. -/
theorem GroupCommensurable.weaklyCommensurable (h : GroupCommensurable G H) :
    GroupWeaklyCommensurable G H := by
  obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := h
  exact groupWeaklyCommensurable_of_finiteIndex
    ((QuotientGroup.quotientBot (G := A)).trans (e.trans (QuotientGroup.quotientBot (G := B)).symm))

end MetaMathlibExt
