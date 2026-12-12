/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GraphTheory.AreVertexMinorClosedClassesChiBoundedWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OPG-36939`), CC BY 4.0 (Open Problem Garden: Are vertex minor closed classes
chi-bounded?). -/

/-- Single local-complementation step at some vertex `v`: edges incident to `v`
are unchanged, while edges among distinct neighbours of `v` are toggled
(OPG-36939). -/
def IsLocalComplStep {V : Type*} (G G' : SimpleGraph V) : Prop :=
  ∃ v : V, ∀ u w : V, G'.Adj u w ↔
    (u ≠ w ∧
      ((u ≠ v ∧ w ≠ v ∧ G.Adj u v ∧ G.Adj w v ∧ ¬ G.Adj u w) ∨
        (G.Adj u w ∧ ¬ (u ≠ v ∧ w ≠ v ∧ G.Adj u v ∧ G.Adj w v))))

/-- Local equivalence: reflexive-transitive closure of single
local-complementation steps (OPG-36939). -/
def LocallyEquivalent {V : Type*} (G G' : SimpleGraph V) : Prop :=
  Relation.ReflTransGen IsLocalComplStep G G'

/-- Vertex minor: `H` is isomorphic to an induced subgraph of some graph locally
equivalent to `G` (local complementations plus vertex deletions, up to the
injective embedding `f`). `H` and `G` may have different (finite) vertex types
(OPG-36939). -/
def IsVertexMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ G' : SimpleGraph V, LocallyEquivalent G G' ∧ ∃ f : W → V,
    Function.Injective f ∧ ∀ u v : W, H.Adj u v ↔ G'.Adj (f u) (f v)

/-- A class of (finite) graphs is vertex-minor closed if it contains every vertex minor
of each of its members (OPG-36939). -/
def IsVertexMinorClosed
    (C : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop) : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V), C G → ∀ (H : SimpleGraph W), IsVertexMinor H G → C H

/-- A class of (finite) graphs is proper if some (finite) graph lies outside it
(OPG-36939). -/
def IsProperGraphClass
    (C : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop) : Prop :=
  ∃ (V : Type) (hF : Fintype V) (hD : DecidableEq V) (G : SimpleGraph V),
    ¬ @C V hF hD G

/-- A class of (finite) graphs is chi-bounded if some function `f` bounds the chromatic
number by `f` of the clique-number bound: whenever every clique (finset of
pairwise-adjacent vertices) of `G` has at most `k` vertices, `G` admits a
colouring with `f k` colours (OPG-36939). -/
def IsChiBounded
    (C : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop) : Prop :=
  ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    C G → ∀ k : ℕ,
    (∀ s : Finset V, (∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) → s.card ≤ k) →
    ∃ c : V → Fin (f k), ∀ u v : V, G.Adj u v → c u ≠ c v

/-- OPG-36939: is every proper vertex-minor closed class of graphs
chi-bounded? -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def vertex_minor_chi_bounded : Prop :=
  ∀ (C : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop),
    IsVertexMinorClosed C → IsProperGraphClass C →
    IsChiBounded C

-- Carried source audit `OPG-36939` (see the Moved/ record).

/--
Resolved true: Holds. Davies proves Geelen's conjecture that every proper vertex-minor-closed
class of graphs is chi-bounded. Encoding checked: local complementation toggles exactly the
edges among distinct neighbours of v, vertex minor is an induced subgraph of a locally
equivalent graph via an injective map, and closure implies isomorphism- and instance-invariance.
Proper means some finite graph is excluded; chi-bounded means a colouring with f(k) colours
whenever cliques have size <= k. An arbitrary f can be made monotone, and k=0 forces an empty
vertex set. This is the standard notion. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: J. Davies, Vertex-minor-closed classes
are chi-bounded, Combinatorica 42 (2022) 1049-1079 (DOI 10.1007/s00493-021-4767-3, confirmed via
Crossref), https://arxiv.org/abs/2008.05069. Moved from
`OpenConjectures/GraphTheory/AreVertexMinorClosedClassesChiBounded`.
-/
public theorem_wanted vertex_minor_chi_bounded_holds : vertex_minor_chi_bounded

end MathlibExt.GraphTheory.AreVertexMinorClosedClassesChiBoundedWanted
