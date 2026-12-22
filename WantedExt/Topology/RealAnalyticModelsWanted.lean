/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Real-analytic models of differentiable manifolds

For regularities $1 \le k \le k'$, where $\omega$ (real-analytic) is the top element `⊤` of
`WithTop ℕ∞`, every $C^k$ manifold is $C^k$-diffeomorphic to a $C^{k'}$ manifold, and two
$C^{k'}$ manifolds that are $C^k$-diffeomorphic are $C^{k'}$-diffeomorphic. Manifolds here are
Hausdorff, second-countable types modelled on $\mathbb{R}^n$ without boundary.
-/

@[expose] public section

namespace WantedExt.Topology.RealAnalyticModelsWanted

open scoped Manifold ContDiff

/-- **Real-analytic models of differentiable manifolds.** Let $n$ be a natural number and let
$k \le k'$ be regularities in `WithTop ℕ∞` with $k \ge 1$, where $\omega$ (real-analytic) is `⊤`.
Manifolds are Hausdorff, second-countable types with charts in $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`), without boundary. Then every $C^k$ manifold $M$ is
$C^k$-diffeomorphic to some $C^{k'}$ manifold $M'$; and any two $C^{k'}$ manifolds that are
$C^k$-diffeomorphic are $C^{k'}$-diffeomorphic.

Source: F. Paulin, *Géométrie différentielle élémentaire*, ENS lecture notes (preliminary version
2006–2007), Théorème 2.12, p. 21, states both assertions for $k \le k'$ in
$(\mathbb{N} \setminus \{0\}) \cup \{\infty, \omega\}$. -/
public theorem_wanted realAnalyticModels :
    ∀ (n : ℕ) (k k' : WithTop ℕ∞), 1 ≤ k → k ≤ k' →
      (∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) k M],
        ∃ (M' : Type) (_ : TopologicalSpace M') (_ : T2Space M')
          (_ : SecondCountableTopology M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M'),
          IsManifold (𝓡 n) k' M' ∧ Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M M' k)) ∧
      (∀ (M M' : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) k' M]
          [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) k' M'],
        Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M M' k) →
          Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M M' k'))

end WantedExt.Topology.RealAnalyticModelsWanted
