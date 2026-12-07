/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree.Depth
public import CSLibExt.Algorithms.Lean.DataStructures.LinkCutTree

/-!
# Lowest common ancestors from Euler-tour depth minima
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EulerTourTree.Tree

/-- A lowest common ancestor lies on both root paths and is at least as deep
as every common vertex. On a valid tree, a vertex's index in either root path
is its depth in edges; the paths include their targets. -/
def IsLowestCommonAncestor {V : Type*} [DecidableEq V]
    (t : Tree V) (u v w : V) : Prop :=
  ∃ pu pv : List V,
    LinkCutTree.rootPath u t = some pu ∧
    LinkCutTree.rootPath v t = some pv ∧
    w ∈ pu ∧ w ∈ pv ∧
    ∀ x : V, x ∈ pu → x ∈ pv → pu.idxOf x ≤ pu.idxOf w

/-- **Lowest common ancestors from Euler-tour depth minima.** In a finite,
nonempty rooted ordered tree with distinct vertex labels, the inclusive interval
between the first Euler-tour occurrences of two vertices has a minimum-depth
visit, and every such visit returns their lowest common ancestor. Ties can
change the index but not the vertex. This includes equal query vertices, whose
interval is a singleton, and counts each vertex as its own ancestor.

`Tree` is intrinsically finite and nonempty; `hvalid` requires distinct labels.
`depthTour 0 t` records the root and every edge-traversal destination, including
returns to parents, with depths measured in edges from the root. Its length is
`2 * size t - 1` by `depthTour_length_add_one`; forgetting depths gives `tour t`
by `map_fst_depthTour`. `idxOf` selects first occurrences, and the bounds below
ensure they exist. `Fin` indices exclude visits outside the tour.

Source: M. A. Bender and M. Farach-Colton, *The LCA Problem Revisited*, LATIN
2000, §2, Lemma 3, Observation 4 and footnote 1.
https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf -/
theorem_wanted lowest_common_ancestor_of_depth_minimum
    {V : Type*} [DecidableEq V] (t : Tree V) (hvalid : Valid t)
    (u v : V) (hu : u ∈ vertices t) (hv : v ∈ vertices t) :
    let E := depthTour 0 t
    let fu := (tour t).idxOf u
    let fv := (tour t).idxOf v
    let a := min fu fv
    let b := max fu fv
    let IsMinimum := fun i : Fin E.length =>
      a ≤ i.val ∧ i.val ≤ b ∧
        ∀ j : Fin E.length, a ≤ j.val → j.val ≤ b →
          (E.get i).2 ≤ (E.get j).2
    fu < E.length ∧ fv < E.length ∧
      ∃ w : V, IsLowestCommonAncestor t u v w ∧
        (∃ i : Fin E.length, IsMinimum i) ∧
        ∀ i : Fin E.length, IsMinimum i → (E.get i).1 = w

end Cslib.Algorithms.Lean.EulerTourTree.Tree
