/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.ContinuousMap.Basic

/-! # Inflation–restriction for continuous nonabelian cocycles -/

namespace MetaMathlibExt

/-- **Inflation–restriction in degree one for continuous cocycles.** Let $H$ be a closed normal
subgroup of the topological group $G$, and let $M$ be a topological group with a continuous
$G$-action by group automorphisms. The sequence of pointed sets
$1 \to H^1_{\mathrm{cont}}(G/H,M^H) \to H^1_{\mathrm{cont}}(G,M) \to
H^1_{\mathrm{cont}}(H,M)$, with inflation followed by restriction, is exact.

The statement uses cocycle representatives with the convention
$a'(g) = m^{-1}a(g)\,g(m)$ for cohomologous cocycles. A quotient cocycle is a continuous map
$G/H \to M$ taking values in $M^H$ whose pullback is a cocycle; this expresses the cocycle
condition for the induced action on $M^H$ using representatives in $G$.

The first equivalence says that if inflation makes a quotient cocycle a coboundary, then an
$H$-fixed element already trivialises the quotient cocycle. The second says that a cocycle
restricts to a coboundary on $H$ exactly when its class is inflated from the quotient. For
abelian $M$ these are the corresponding kernel and image conditions in continuous cohomology.

Source: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 draft,
[Proposition 1.113, pp. 44–45](https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf). -/
public theorem_wanted continuous_nonabelian_inflation_restriction_one
    {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MulDistribMulAction G M] [ContinuousSMul G M]
    (H : Subgroup G) [H.Normal] (_hH : IsClosed (H : Set G)) :
    let proj : G → G ⧸ H := QuotientGroup.mk' H
    let fixed : M → Prop := fun m ↦ ∀ h : H, (h : G) • m = m
    let cocycle : (G → M) → Prop := fun a ↦ ∀ g k, a (g * k) = a g * (g • a k)
    let quotientCocycle : C(G ⧸ H, M) → Prop := fun b ↦
      (∀ x, fixed (b x)) ∧ cocycle (fun g ↦ b (proj g))
    (∀ b : C(G ⧸ H, M), quotientCocycle b →
      ((∃ m : M, ∀ g : G, b (proj g) = m⁻¹ * (g • m)) ↔
        ∃ m : M, fixed m ∧ ∀ g : G, b (proj g) = m⁻¹ * (g • m))) ∧
    (∀ a : C(G, M), cocycle a →
      ((∃ m : M, ∀ h : H, a (h : G) = m⁻¹ * ((h : G) • m)) ↔
        ∃ b : C(G ⧸ H, M), quotientCocycle b ∧
          ∃ m : M, ∀ g : G, a g = m⁻¹ * b (proj g) * (g • m)))

end MetaMathlibExt
