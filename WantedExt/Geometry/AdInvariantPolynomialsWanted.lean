/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section

open scoped ContDiff

namespace MathlibExt.Geometry.AdInvariantPolynomialsWanted

/-- **Ad-invariant polynomials on a Lie algebra.** For a finite-dimensional Hausdorff smooth
Lie group $G$ without boundary over a field $\mathbb K$ with an `RCLike` structure (encoding
$\mathbb R$ or $\mathbb C$), define $I^k(G)$ to be the subspace of $k$-multilinear forms
$P : (T_1 G)^k \to \mathbb K$ satisfying
$P(X_{\sigma(1)}, \ldots, X_{\sigma(k)}) = P(X_1, \ldots, X_k)$ for every permutation
$\sigma$, and
$P(\operatorname{Ad}(g)X_1, \ldots, \operatorname{Ad}(g)X_k) = P(X_1, \ldots, X_k)$
for every $g \in G$. Here $k \in \mathbb N$, the Lie algebra is `GroupLieAlgebra I G`,
and $\operatorname{Ad}(g) = d(h \mapsto ghg^{-1})_1$. The subtype specifies the entire
subspace by an if-and-only-if membership condition.

Sources: S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II,
Interscience, 1969, Ch. XII, §1, pp. 293–297; J. W. Milnor and J. D. Stasheff,
[*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press,
1974, Appendix C, pp. 297–299. -/
def_wanted adInvariantPolynomials
    (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (H : Type*) [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
    (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace H G]
    [LieGroup I ∞ G] (k : ℕ) :
    {S : Submodule 𝕜
        (MultilinearMap (RingHom.id 𝕜) (fun _ : Fin k => GroupLieAlgebra I G) 𝕜) //
      ∀ P, P ∈ S ↔
        (∀ (σ : Equiv.Perm (Fin k)) (X : Fin k → GroupLieAlgebra I G),
          P (fun i => X (σ i)) = P X) ∧
        (∀ (g : G) (X : Fin k → GroupLieAlgebra I G),
          P (fun i => mfderiv I I (fun h : G => g * h * g⁻¹) (1 : G) (X i)) = P X)}

end MathlibExt.Geometry.AdInvariantPolynomialsWanted
