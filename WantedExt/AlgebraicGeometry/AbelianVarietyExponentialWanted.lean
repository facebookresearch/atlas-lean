/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.Diffeomorph
public import MathlibExt.AlgebraicGeometry.AbelianSchemes
public import MathlibExt.AlgebraicGeometry.AnalyticRealization
public import MathlibExt.Geometry.Manifold.Instances.LatticeQuotient

/-!
# The exponential and the lattice of periods of a complex abelian variety

For an abelian variety $A$ over $\mathbb{C}$ of dimension $g$, the exponential of the complex Lie
group $A(\mathbb{C})$ is a surjective holomorphic homomorphism from its tangent space at the origin
whose kernel, the lattice of periods, is a full lattice; it induces an isomorphism of the complex
torus $T_A / \Gamma_A$ with $A(\mathbb{C})$. The complex points carry the analytic topology of
`MathlibExt.AlgebraicGeometry.ComplexAnalytification`, a complex manifold structure for which
regular functions are holomorphic (`MathlibExt.AlgebraicGeometry.AnalyticRealization`), and the
group law of the points of the abelian scheme (`AbelianScheme.Points`).

## References

* [J. S. Milne, *Abelian Varieties* (Chapter I, Proposition 2.1, pp. 10–11)][milne2008abelian]
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AbelianVarietyExponential

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open scoped CategoryTheory.MonObj Manifold ContDiff

/-- **The exponential and the lattice of periods of a complex abelian variety.** Let $A$ be an
abelian variety over $\mathbb{C}$ (an abelian scheme over $\operatorname{Spec} \mathbb{C}$) that is
smooth of relative dimension $g$. Its complex points $A(\mathbb{C})$, which are its points over
$\operatorname{Spec} \mathbb{C}$, carry the group law of these points, their analytic topology and
a complex manifold structure modelled on $\mathbb{C}^g$ for which every regular function is
holomorphic. Holomorphic means complex smooth ($C^\infty$). As at every point of a manifold, the
tangent space $T_A$ of $A(\mathbb{C})$ at the origin is the model space $\mathbb{C}^g$ of the
charts. Then:

1. There is a unique map $\exp_A \colon T_A \to A(\mathbb{C})$ that is holomorphic and a group
   homomorphism and such that, for each $v \in T_A$, the map $z \mapsto \exp_A(z v)$ is the
   one-parameter subgroup corresponding to $v$: a holomorphic homomorphism
   $\mathbb{C} \to A(\mathbb{C})$ whose differential at $0$ sends $1$ to $v$. The differential of
   $\exp_A$ at $0$ is the identity of $T_A$.
2. The map $\exp_A$ is surjective, and its kernel $\Gamma_A$, the set of $v$ with $\exp_A(v)$ the
   origin, is $\mathbb{Z} e_1 + \dots + \mathbb{Z} e_{2g}$ for some $e_1, \dots, e_{2g} \in T_A$
   linearly independent over $\mathbb{R}$.
3. The subgroup $\Gamma_A$ is discrete. Give the torus $T_A / \Gamma_A$ the complex structure whose
   charts are local inverses of the quotient map. There is a biholomorphic map
   $\Phi \colon T_A / \Gamma_A \to A(\mathbb{C})$, a group homomorphism, with
   $\Phi(v + \Gamma_A) = \exp_A(v)$ for all $v \in T_A$. As $T_A$ is $\mathbb{C}^g$, it is an
   isomorphism $\mathbb{C}^g / L \simeq A(\mathbb{C})$ for the full lattice $L = \Gamma_A$.

The hypothesis $g \ge 1$ is part of the setting; no conclusion depends on it.

Source: [J. S. Milne, *Abelian Varieties*
(Chapter I, §2, Proposition 2.1, pp. 10–11)][milne2008abelian] for items 1 and 2, with
one-parameter subgroups as defined before it (p. 10), and with lattices
$\mathbb{Z} e_1 + \dots + \mathbb{Z} e_r$, which are the discrete subgroups, as recalled in its
proof (p. 11); [J. S. Milne, *Abelian Varieties* (Chapter I, §2, p. 11)][milne2008abelian] for
item 3: $V / L \approx A(\mathbb{C})$ in the proof of Proposition 2.1 and
$A(\mathbb{C}) \approx \mathbb{C}^g / L$ in the remark after it. -/
public theorem_wanted exists_exp_lattice_of_periods
    (A : AbelianScheme (Spec (CommRingCat.of ℂ))) (g : ℕ) (_hg : 1 ≤ g)
    [SmoothOfRelativeDimension g A.model.hom]
    [AnalyticManifold A.model g] [RegularFunctions A.model g] :
    let pt : space A.model → A.Points (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) :=
      fun p => Over.homMk (ComplexPoints.hom p) (ComplexPoints.hom_comp p)
    let IsOneParameterSubgroup : (ℂ → space A.model) → CoordinateSpace g → Prop := fun φ v =>
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, CoordinateSpace g) ∞ φ ∧
        (∀ z w : ℂ, pt (φ (z + w)) = pt (φ z) * pt (φ w)) ∧
        mfderiv 𝓘(ℂ) 𝓘(ℂ, CoordinateSpace g) φ 0 (1 : ℂ) = v
    let IsExp : (CoordinateSpace g → space A.model) → Prop := fun e =>
      ContMDiff 𝓘(ℂ, CoordinateSpace g) 𝓘(ℂ, CoordinateSpace g) ∞ e ∧
        (∀ v w : CoordinateSpace g, pt (e (v + w)) = pt (e v) * pt (e w)) ∧
        ∀ v : CoordinateSpace g, IsOneParameterSubgroup (fun z => e (z • v)) v
    ∃ exp : CoordinateSpace g → space A.model,
      (IsExp exp ∧ ∀ e, IsExp e → e = exp) ∧
      mfderiv 𝓘(ℂ, CoordinateSpace g) 𝓘(ℂ, CoordinateSpace g) exp 0 =
        ContinuousLinearMap.id ℂ (CoordinateSpace g) ∧
      Function.Surjective exp ∧
      ∃ b : Fin (2 * g) → CoordinateSpace g, LinearIndependent ℝ b ∧
        {v | pt (exp v) = 1} = (Submodule.span ℤ (Set.range b) : Set (CoordinateSpace g)) ∧
        ∃ (_ : DiscreteTopology (Submodule.span ℤ (Set.range b)))
          (Φ : (CoordinateSpace g ⧸ Submodule.span ℤ (Set.range b)) ≃ₘ^∞⟮𝓘(ℂ, CoordinateSpace g),
            𝓘(ℂ, CoordinateSpace g)⟯ space A.model),
          (∀ v, Φ (Submodule.Quotient.mk v) = exp v) ∧
            ∀ x y, pt (Φ (x + y)) = pt (Φ x) * pt (Φ y)

end WantedExt.AlgebraicGeometry.AbelianVarietyExponential
