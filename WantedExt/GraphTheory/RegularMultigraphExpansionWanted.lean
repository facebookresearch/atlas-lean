/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMap
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Expansion parameters of a regular multigraph

The definitions and their characterizations are recorded together in
`expansion_parameters_spec`.
-/

@[expose] public section

open scoped BigOperators
open Finset Matrix
open MathlibExt.Combinatorics

namespace MathlibExt.GraphTheory.RegularMultigraphExpansionWanted

/-- The normalized adjacency operator on real functions on the vertices. -/
noncomputable def walkOperator {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : RotationMap V L) (f : V → ℝ) : V → ℝ :=
  fun v => (G.adjMatrix *ᵥ f) v / Fintype.card L

/-- The infimum of the existing nonnegative spectral bounds. -/
noncomputable def spectralExpansion {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : RotationMap V L) : ℝ :=
  sInf {c : ℝ | G.IsNDLambdaGraph c}

/-- The supremum of mean-zero Rayleigh quotients, or zero for at most one vertex. -/
noncomputable def secondEigenvalue {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : RotationMap V L) : ℝ :=
  if Fintype.card V ≤ 1 then 0 else
    sSup {r : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ (𝔼 v, f v) = 0 ∧
      r = (𝔼 v, f v * walkOperator G f v) / (𝔼 v, f v ^ 2)}

/-- The number of labelled darts leaving `S`, counting parallel edges with multiplicity. -/
def boundaryDarts {V L : Type*} [Fintype L] [DecidableEq V]
    (G : RotationMap V L) (S : Finset V) : ℕ :=
  ((S ×ˢ (Finset.univ : Finset L)).filter fun p => (G.rot p).1 ∉ S).card

/-- The infimum of boundary-to-size ratios for nonempty sets of at most half the vertices,
or zero for at most one vertex. -/
noncomputable def edgeExpansion {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    (G : RotationMap V L) : ℝ :=
  if Fintype.card V ≤ 1 then 0 else
    sInf {r : ℝ | ∃ S : Finset V, S.Nonempty ∧ 2 * S.card ≤ Fintype.card V ∧
      r = (boundaryDarts G S : ℝ) / S.card}

/-- Spectral expansion, second eigenvalue and edge expansion of a finite regular multigraph
of positive degree. The walk operator fixes constants and is self-adjoint for uniform averages.
Its least nonnegative mean-zero spectral bound is the largest absolute mean-zero eigenvalue;
the second eigenvalue is the supremum of mean-zero Rayleigh quotients and lies between the
negative and positive spectral expansion. Edge expansion is the minimum of the labelled-dart
boundary-to-size ratios over nonempty sets containing at most half the vertices.

For at most one vertex all three parameters are zero; the eigenvalue and nonempty-cut
characterizations apply when there are at least two vertices. Empty-type averages use
`Finset.expect`'s zero convention. Thus no cancellation by the vertex count is assumed there.

Sources: S. Hoory, N. Linial and A. Wigderson, "Expander Graphs and Their Applications",
Bulletin of the American Mathematical Society (2006); S. Arora and B. Barak,
"Computational Complexity: A Modern Approach", Cambridge University Press (2009);
O. Reingold, S. Vadhan and A. Wigderson, "Entropy Waves, the Zig-Zag Graph Product, and New
Constant-Degree Expanders", Annals of Mathematics (2002), Definitions 2.1 and 2.2. -/
public theorem_wanted expansion_parameters_spec {V L : Type*}
    [Fintype V] [Fintype L] [DecidableEq V] (G : RotationMap V L)
    (hD : 0 < Fintype.card L) :
    (∀ (f : V → ℝ) (v : V),
      walkOperator G f v = (∑ i : L, f (G.rot (v, i)).1) / Fintype.card L) ∧
    (∀ a : ℝ, walkOperator G (fun _ => a) = fun _ => a) ∧
    (∀ f g : V → ℝ,
      (𝔼 v, f v * walkOperator G g v) = (𝔼 v, walkOperator G f v * g v)) ∧
    (∀ c : ℝ, G.IsNDLambdaGraph c ↔
      0 ≤ c ∧ ∀ f : V → ℝ, (𝔼 v, f v) = 0 →
        (𝔼 v, walkOperator G f v ^ 2) ≤ c ^ 2 * (𝔼 v, f v ^ 2)) ∧
    IsLeast {c : ℝ | G.IsNDLambdaGraph c} (spectralExpansion G) ∧
    (1 < Fintype.card V →
      IsGreatest {a : ℝ | ∃ (μ : ℝ) (f : V → ℝ),
        f ≠ 0 ∧ (𝔼 v, f v) = 0 ∧ walkOperator G f = μ • f ∧ a = |μ|}
        (spectralExpansion G)) ∧
    (1 < Fintype.card V →
      IsLUB {r : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ (𝔼 v, f v) = 0 ∧
        r = (𝔼 v, f v * walkOperator G f v) / (𝔼 v, f v ^ 2)}
        (secondEigenvalue G)) ∧
    (-spectralExpansion G ≤ secondEigenvalue G ∧
      secondEigenvalue G ≤ spectralExpansion G) ∧
    (1 < Fintype.card V →
      IsLeast {r : ℝ | ∃ S : Finset V, S.Nonempty ∧ 2 * S.card ≤ Fintype.card V ∧
        r = (boundaryDarts G S : ℝ) / S.card} (edgeExpansion G)) ∧
    (Fintype.card V ≤ 1 →
      spectralExpansion G = 0 ∧ secondEigenvalue G = 0 ∧ edgeExpansion G = 0)

end MathlibExt.GraphTheory.RegularMultigraphExpansionWanted
