/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.TreeMetric

/-!
# Diameter endpoints and two sweeps in a finite tree

The four-point inequality gives two consequences for the ordinary, unweighted graph metric.
Any diameter pair certifies all eccentricities. Moreover any farthest vertex from an arbitrary
start is itself a diameter endpoint, regardless of how ties are resolved.
-/

public section

namespace SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

private theorem tree_four_point_small {W : Type} [Finite W] {G : SimpleGraph W} (h : G.IsTree)
    (x y z t : W) : G.dist x y + G.dist z t ≤
      max (G.dist x z + G.dist y t) (G.dist x t + G.dist y z) := by
  let _ := Fintype.ofFinite W
  have metric : MathlibExt.Biology.Phylogenetics.Buneman.IsTreeMetric
      (fun a b : W => (G.dist a b : ℝ)) := by
    refine ⟨W, inferInstance, G, h, fun _ => 1, id, fun _ _ => zero_lt_one, ?_⟩
    intro a b p hp
    obtain ⟨q, hq⟩ := h.connected.exists_walk_length_eq_dist a b
    have heq := (h.existsUnique_path a b).unique hp (q.isPath_of_length_eq_dist hq)
    have len : p.length = G.dist a b := heq ▸ hq
    simp [← len, Walk.length_edges]
  exact_mod_cast metric.fourPointCondition x y z t

private theorem tree_four_point [Finite V] (ht : T.IsTree) (x y z t : V) :
    T.dist x y + T.dist z t ≤ max (T.dist x z + T.dist y t) (T.dist x t + T.dist y z) := by
  classical
  let _ := Fintype.ofFinite V
  let f := Iso.map (Fintype.equivFin V) T
  have h := tree_four_point_small (f.isTree_iff.mp ht) (f x) (f y) (f z) (f t)
  simpa only [f.dist_eq] using h

private theorem tree_ediam_ne_top [Finite V] (ht : T.IsTree) : T.ediam ≠ ⊤ := by
  let _ := ht.connected.nonempty
  exact connected_iff_ediam_ne_top.mp ht.connected

/-- **Two diameter endpoints determine every eccentricity in a finite tree.** If `a` and
`b` realize the diameter, then the eccentricity of any `x` is the larger of its ordinary
graph distances to `a` and `b`. The same endpoints work simultaneously for all vertices,
including on the singleton tree.

Source: Bergé and Habib, [§1, pp. 1–2](https://arxiv.org/pdf/2105.12150v1#page=2), for tree
diameter sweeps. The endpoint formula is proved here from the four-point inequality. -/
theorem IsTree.eccent_eq_max_dist_of_diameter [Finite V] (ht : T.IsTree) {a b : V}
    (hab : T.dist a b = T.diam) (x : V) :
    T.eccent x = (max (T.dist x a) (T.dist x b) : ℕ) := by
  have bound (v w : V) : T.dist v w ≤ T.diam := dist_le_diam (tree_ediam_ne_top ht)
  have castD (v w : V) := (ht.connected.preconnected v w).coe_dist_eq_edist
  apply le_antisymm
  · apply (T.eccent_le_iff x _).mpr
    intro y
    have four := tree_four_point ht x y a b
    have ya := bound y a; have yb := bound y b
    have hxy : T.dist x y ≤ max (T.dist x a) (T.dist x b) := by omega
    rw [← castD]; exact_mod_cast hxy
  · rcases le_total (T.dist x a) (T.dist x b) with h | h
    · rw [max_eq_right h, castD]; exact T.edist_le_eccent
    · rw [max_eq_left h, castD]; exact T.edist_le_eccent

/-- **Any first sweep in a finite tree ends at a peripheral vertex.** If `u` is farthest
from `s`, then the eccentricity of `u` equals the diameter. No uniqueness or prescribed
ordering of equally distant vertices is needed.

Source: Bergé and Habib, [§1, pp. 1–2 and §3, p. 8](https://arxiv.org/pdf/2105.12150v1#page=2),
for choosing a farthest vertex as the first sweep of the tree diameter method. -/
theorem IsTree.eccent_eq_diam_of_farthest [Finite V] (ht : T.IsTree) {s u : V}
    (hu : ∀ x, T.dist s x ≤ T.dist s u) : T.eccent u = T.diam := by
  let _ := ht.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  rw [ht.eccent_eq_max_dist_of_diameter hab]
  have four := tree_four_point ht s u a b
  have ha := hu a; have hb := hu b
  have ua := T.dist_le_diam (u := u) (v := a) (tree_ediam_ne_top ht)
  have ub := T.dist_le_diam (u := u) (v := b) (tree_ediam_ne_top ht)
  exact_mod_cast (show max (T.dist u a) (T.dist u b) = T.diam by omega)

/-- **Two farthest-vertex sweeps give the tree diameter.** Start anywhere in a finite
tree, choose any farthest vertex `u`, and choose any farthest vertex `v` from `u`.
Then the distance between `u` and `v` is the diameter; both choices may break ties arbitrarily.

Source: Bergé and Habib, [§1, pp. 1–2 and §3, p. 8](https://arxiv.org/pdf/2105.12150v1#page=2),
for the two-sweep rule and its exactness on trees. -/
theorem IsTree.two_sweep_dist_eq_diam [Finite V] (ht : T.IsTree) {s u v : V}
    (hu : ∀ x, T.dist s x ≤ T.dist s u) (hv : ∀ x, T.dist u x ≤ T.dist u v) :
    T.dist u v = T.diam := by
  obtain ⟨b, hb⟩ := T.exists_edist_eq_eccent_of_finite u
  rw [ht.eccent_eq_diam_of_farthest hu, ← (ht.connected.preconnected u b).coe_dist_eq_edist] at hb
  have hb' : T.dist u b = T.diam := by exact_mod_cast hb
  exact le_antisymm (T.dist_le_diam (tree_ediam_ne_top ht)) (hb' ▸ hv b)

/-- **A two-sweep eccentricity certificate exists from every starting vertex.** Starting
at `s`, one may choose a farthest `u` and then a farthest `v` from `u`. The resulting pair
realizes the diameter and suffices to recover all vertex eccentricities from two distances.

Source: Bergé and Habib, [§1, pp. 1–2](https://arxiv.org/pdf/2105.12150v1#page=2), for the
exact two-sweep method on trees. The joint eccentricity certificate is derived here. -/
theorem IsTree.exists_two_sweep_certificate [Finite V] (ht : T.IsTree) (s : V) :
    ∃ u v, (∀ x, T.dist s x ≤ T.dist s u) ∧ (∀ x, T.dist u x ≤ T.dist u v) ∧
      T.dist u v = T.diam ∧ ∀ x, T.eccent x = (max (T.dist x u) (T.dist x v) : ℕ) := by
  have farthest (z : V) : ∃ w, ∀ x, T.dist z x ≤ T.dist z w := by
    obtain ⟨w, hw⟩ := T.exists_edist_eq_eccent_of_finite z
    refine ⟨w, fun x => ?_⟩
    have bound : T.edist z x ≤ T.edist z w := hw.symm ▸ T.edist_le_eccent
    rw [← (ht.connected.preconnected z x).coe_dist_eq_edist,
        ← (ht.connected.preconnected z w).coe_dist_eq_edist] at bound
    exact_mod_cast bound
  obtain ⟨u, hu⟩ := farthest s
  obtain ⟨v, hv⟩ := farthest u
  have diam := ht.two_sweep_dist_eq_diam hu hv
  exact ⟨u, v, hu, hv, diam, ht.eccent_eq_max_dist_of_diameter diam⟩

end SimpleGraph
