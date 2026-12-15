/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMulTreesDefs
public import Mathlib.Data.Finset.SymmDiff

/-!
# Relabeling the taxa in an RF split set

A bijection of the common taxon set takes both orientations of each split to
the corresponding sides. The symmetric difference and its RF normalization
are preserved if the same bijection is used in both trees.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open scoped symmDiff

/-- **Relabel a side by a taxon bijection.** This is injective on finite sets.

Source: derived here. -/
def relabelSides {X Y : Type} (e : X ≃ Y) : Finset X ↪ Finset Y :=
  ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩

private theorem relabel_filter {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (P : Y → Prop) [DecidablePred P] [DecidablePred (fun x => P (e x))] :
    (Finset.univ.filter fun x => P (e x)).map e.toEmbedding = Finset.univ.filter P := by
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, h⟩
    change e x = y at h
    rwa [h] at hx
  · intro hy
    exact ⟨e.symm y, by simpa only [Equiv.apply_symm_apply] using hy, e.apply_symm_apply y⟩

/-- **Relabeling of all split sides.** Changing the taxon indices does not change which
vertices are closer to either endpoint.

Source: derived here. -/
theorem splitSides_relabel {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph V) (e : X ≃ Y) (label : Y → V) :
    (splitSides G (label ∘ e)).map (relabelSides e) = splitSides G label := by
  classical
  have hs (u v : V) : (relabelSides e) (Finset.univ.filter fun x : X =>
      G.dist (label (e x)) v < G.dist (label (e x)) u) =
        Finset.univ.filter (fun y : Y => G.dist (label y) v < G.dist (label y) u) := by
    exact relabel_filter e (fun y : Y => G.dist (label y) v < G.dist (label y) u)
  ext s
  simp only [splitSides, Finset.mem_map, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, hh⟩
    exact ⟨u, v, huv, (hs u v).symm.trans hh⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨_, ⟨u, v, huv, rfl⟩, hs u v⟩

private theorem map_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (s t : Finset α) : (s ∆ t).map e = s.map e ∆ t.map e := by
  rw [Finset.symmDiff_def, Finset.symmDiff_def, Finset.map_union, Finset.map_sdiff,
    Finset.map_sdiff]

/-- **RF distance is invariant under common reindexing.**

Source: derived here. -/
theorem ordinaryRF_relabel {V W X Y : Type} [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (G : SimpleGraph V) (H : SimpleGraph W)
    (e : X ≃ Y) (g : Y → V) (h : Y → W) :
    ordinaryRF G H (g ∘ e) (h ∘ e) = ordinaryRF G H g h := by
  classical
  unfold ordinaryRF
  have hh := congrArg Finset.card (map_symmDiff (relabelSides e)
    (splitSides G (g ∘ e)) (splitSides H (h ∘ e)))
  rw [Finset.card_map, splitSides_relabel G e g, splitSides_relabel H e h] at hh
  rw [hh]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
