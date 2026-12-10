/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.GDelta.Basic
public import MathlibExt.Analysis.FunctionalAnalysis.ScottishBook15Point1

/-!
# Open mapping theorem for Fréchet spaces

A Fréchet space here is a locally convex topological vector space over the reals or the complex
numbers whose underlying real space is of type (F): its topology is induced by a complete
translation-invariant metric.

## Reference

Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS, 2008–2009, Definition 3.15
(pp. 113–114) and Theorem 6.26 (pp. 197–198),
<https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf>.
-/

@[expose] public section

open Function Set

namespace MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted

open MathlibExt.Analysis.FunctionalAnalysis.ScottishBook15Point1Wanted (IsTypeF)

/-- **Open mapping theorem for Fréchet spaces.** Let $\Bbbk$ be $\mathbb{R}$ or $\mathbb{C}$, and
let $E$ and $F$ be Fréchet spaces over $\Bbbk$: vector spaces over $\Bbbk$ with topologies for
which multiplication by scalars in $\Bbbk$ is continuous, that are locally convex, and whose
underlying real vector spaces (the real scalar multiplication being the restriction of the one by
$\Bbbk$) are of type (F). So addition and real scalar multiplication are continuous, and the
topology is induced by a metric $d$ that is translation invariant,
$d(x + z, y + z) = d(x, y)$, and complete: every Cauchy sequence for $d$ converges for $d$.
Let $T : E \to F$ be a continuous $\Bbbk$-linear map.

1. If $T$ is surjective, then $T$ maps every open subset of $E$ to an open subset of $F$, and its
   kernel $N = \ker T$ is closed. There is a $\Bbbk$-linear homeomorphism from $E/N$, with its
   quotient topology, onto $F$ that sends $x + N$ to $Tx$ for every $x \in E$. The quotient
   $E/N$ is again a Fréchet space over $\Bbbk$ in the sense above.
2. If $T$ is not surjective, then its range $T(E)$ is meagre in $F$.

The zero map is included: it is surjective exactly when $F = \{0\}$.

Source: Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS, 2008–2009,
Theorem 6.26 and the remark on the range of a map that is not onto, pp. 197–198, with
Definition 3.15(3), pp. 113–114, for Fréchet spaces. The closed kernel and the quotient being
Fréchet are from the proof of Theorem 6.26, which refers to Exercise E.45(i), pp. 119–120. -/
public theorem_wanted open_mapping_frechet {𝕜 E F : Type} [RCLike 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
    (hE : IsTypeF E) (hF : IsTypeF F) (T : E →L[𝕜] F) :
    (Surjective T →
      IsOpenMap T ∧ IsClosed (LinearMap.ker (T : E →ₗ[𝕜] F) : Set E) ∧
        (∃ e : (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ≃L[𝕜] F,
          ∀ x : E, e (Submodule.Quotient.mk x) = T x) ∧
        IsTypeF (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ∧
        LocallyConvexSpace ℝ (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ∧
        ContinuousSMul 𝕜 (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F))) ∧
      (¬ Surjective T → IsMeagre (range T))

end MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted
