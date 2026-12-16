/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsDesignatedLeaves
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

/-!
# Ancestors in the unit-marker trees

Every vertex reaches the hub in at most four parent steps. Moving between the
typed and numeric vertex indices preserves these steps, so the graph-theoretic
child sides can be read from the finite ancestor chains.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open Function

private theorem parent_hub {n m : ℕ} (b : Bool) : vertexParent b (hub : Vertex n m) = hub := rfl

/-- **All parent chains reach the hub.** Four steps suffice, including a leaf
in a right-hand gadget and the intervening branch junction.

Source: derived here. -/
theorem vertexParent_four {n m : ℕ} (b : Bool) (v : Vertex n m) :
    (vertexParent b)^[4] v = hub := by
  rcases v with u | ⟨s, k⟩ | ⟨j, k | ⟨i, k⟩⟩
  · rfl
  · fin_cases k <;> cases b <;> rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> cases b <;> rfl

/-- **Read a nonroot ancestor in four positions.** A later parent step remains at the hub.

Source: derived here. -/
theorem nonrootAncestor_iff {n m : ℕ} (b : Bool) (leaf child : Vertex n m) (hc : child ≠ hub) :
    leaf ∈ parentDescendants (vertexParent b) child ↔
      ∃ i : Fin 4, (vertexParent b)^[i.val] leaf = child := by
  constructor
  · rintro ⟨k, hk⟩
    have hl : k < 4 := by
      by_contra! h
      have he : k - 4 + 4 = k := by omega
      rw [← he, Function.iterate_add_apply, vertexParent_four,
        Function.iterate_fixed (parent_hub b)] at hk
      exact hc hk.symm
    exact ⟨⟨k, hl⟩, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k.val, hk⟩

/-- **Move a parent table to numeric vertices.** The numeric indices use the exact vertex
count of the encoded label list.

Source: derived here. -/
def numberedParent {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool)
    (v : Fin (vertexLabels triple).length) : Fin (vertexLabels triple).length :=
  vertexToCode triple (vertexParent b ((vertexToCode triple).symm v))

@[simp] theorem numberedParent_at_index {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (b : Bool) (v : Vertex n m) :
    numberedParent triple b (vertexToCode triple v) = vertexToCode triple (vertexParent b v) := by
  simp [numberedParent]

/-- **Numeric vertex indices preserve ancestry.**

Source: derived here. -/
theorem numberedParent_descendants_iff {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (b : Bool) (v w : Vertex n m) :
    vertexToCode triple v ∈ parentDescendants (numberedParent triple b) (vertexToCode triple w) ↔
      v ∈ parentDescendants (vertexParent b) w := by
  have h (k : ℕ) : (numberedParent triple b)^[k] (vertexToCode triple v) =
      vertexToCode triple ((vertexParent b)^[k] v) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, numberedParent_at_index]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (vertexToCode triple).injective ((h k).symm.trans hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (h k).trans (congrArg (vertexToCode triple) hk)⟩

/-- **Child sides with typed leaves.** The parent table of the indexed tree gives the same
child-side family when written using numeric vertices or the typed vertex indices.

Source: derived here. -/
theorem childSides_numberedParent {n m : ℕ} (triple : Fin m → Fin 3 → Fin n) (b : Bool) :
    childSides (vertexToCode triple hub) (numberedParent triple b)
      (fun l : LeafId n m => vertexToCode triple (leafVertex l)) =
      childSides hub (vertexParent b) (leafVertex : LeafId n m → Vertex n m) := by
  classical
  unfold childSides
  ext S
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have h (w : Vertex n m) :
      (Finset.univ.filter fun l : LeafId n m => vertexToCode triple (leafVertex l) ∈
        parentDescendants (numberedParent triple b) (vertexToCode triple w)) =
      Finset.univ.filter (fun l => leafVertex l ∈ parentDescendants (vertexParent b) w) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact numberedParent_descendants_iff triple b _ _
  constructor
  · rintro ⟨w, hw, he⟩
    let v := (vertexToCode triple).symm w
    have hv : vertexToCode triple v = w := (vertexToCode triple).apply_symm_apply w
    refine ⟨v, fun hr => hw (hv.symm.trans (congrArg (vertexToCode triple) hr)), ?_⟩
    exact (h v).symm.trans (hv.symm ▸ he)
  · rintro ⟨w, hw, he⟩
    exact ⟨vertexToCode triple w, (vertexToCode triple).injective.ne hw, (h w).trans he⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
