/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.ClarksonShorConfigurationSpace

public section

namespace Cslib.Algorithms.Lean.Geometry.ClarksonShor

/-- **Configuration space.** For finite ground and configuration sets `X` and `P`,
construct the quadruple `(X, P, D, K)` from defining and conflict sets contained in `X`.
For each configuration these sets are disjoint, and at most the fixed number `B` of
configurations have any given defining set. The bound is supplied independently of
`X` and `P`; uniqueness is not required. Neither finite set must be nonempty.

The dimension is the maximum defining-set cardinality, with value zero when `P` is
empty. On a sample `R ⊆ X`, exactly the configurations whose defining sets lie in `R`
and whose conflict sets avoid `R` are active. For `s ∈ Q ⊆ X`, the degree counts the
active configurations on `Q` that contain `s` in their defining sets.

Source: *Computational Geometry*, ETH Zürich, autumn 2013, Chapter 8,
Definitions 8.3 and 8.4,
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%208.pdf>.
See also S. Har-Peled, *Geometric Approximation Algorithms*, revised online
Chapter 22, Definition 22.6.4 (defining and stopping sets),
<https://sarielhp.org/book/chapters/lp.pdf>. -/
def_wanted configurationSpace_spec {α κ : Type*} [DecidableEq α]
    (X : Finset α) (P : Finset κ) (B : ℕ) (D K : P → Finset X)
    (hDK : ∀ Δ, Disjoint (D Δ) (K Δ))
    (hB : ∀ A : Finset X, (Finset.univ.filter fun Δ : P => D Δ = A).card ≤ B) :
    {S : ConfigurationSpace X P B //
      S.defining = D ∧ S.killing = K ∧
      S.dimension = Finset.univ.sup (fun Δ : P => (D Δ).card) ∧
      (P = ∅ → S.dimension = 0) ∧
      (∀ R : Finset X, S.active R =
        Finset.univ.filter fun Δ : P => D Δ ⊆ R ∧ Disjoint (K Δ) R) ∧
      ∀ (Q : Finset X) (s : Q),
        S.degree Q s = ((S.active Q).filter fun Δ => (s : X) ∈ D Δ).card}

end Cslib.Algorithms.Lean.Geometry.ClarksonShor
