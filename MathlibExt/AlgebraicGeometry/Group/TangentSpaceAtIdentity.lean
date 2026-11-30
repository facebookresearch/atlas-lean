/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceSmooth
public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceDualNumbers

/-!
# The tangent space at the identity of a group scheme

For a group scheme `G` over a field `k`, the tangent space `Lie(G) = T_e G = (𝔪_e/𝔪_e²)^∨` at the
identity, its description by dual-number points, the differential of a morphism preserving the
identity, and its dimension for smooth `G`.

## Main results

* `AlgebraicGeometry.GrpObj.tangentSpaceAtIdentity_properties`.
-/

public section

open CategoryTheory MonoidalCategory MonObj IsLocalRing

namespace AlgebraicGeometry

universe u

attribute [local instance] Scheme.stalkAlgebra

variable {k : Type u} [Field k]

-- A morphism of `k`-schemes preserving the identities maps the identity point to the identity
-- point.
private lemma left_pointOfSection_one {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
    (α : G ⟶ H) (hα : η[G] ≫ α = η[H]) :
    α.left (Scheme.pointOfSection η[G]) = Scheme.pointOfSection η[H] :=
  (Scheme.Hom.comp_apply _ _ _).symm.trans
    (congrArg (fun g : 𝟙_ (Over (Spec (.of k))) ⟶ H => g.left (closedPoint k)) hα)

/-- **Tangent space at the identity of a group scheme.** Let `G` be a group scheme over a field `k`
with identity `e`.

1. The tangent space of `G` at the identity, or Lie algebra, is the `k`-vector space
   `Lie(G) = T_e G = (𝔪_e/𝔪_e²)^∨`, the dual of the cotangent space of the local ring `𝒪_{G,e}`,
   whose residue field is `k`.
2. Equivalently, `Lie(G)` is the set of morphisms `Spec k[ε] → G` over `k`, with `ε² = 0`,
   restricting to `e` on `Spec k`.
3. A morphism of `k`-schemes `α : G → H` to a group scheme `H` with `α(e) = e` has a differential
   `dα_e : T_e G → T_e H`, the dual of the map of cotangent spaces induced by the local ring map
   `𝒪_{H,e} → 𝒪_{G,e}`.
4. For `G` smooth of dimension `d` over `k`, `T_e G` has dimension `d`. -/
theorem GrpObj.tangentSpaceAtIdentity_properties (G : Over (Spec (.of k))) [GrpObj G] :
    (GrpObj.lie G =
        Module.Dual k (CotangentSpace (G.left.presheaf.stalk (Scheme.pointOfSection η[G]))) ∧
      Function.Surjective (algebraMap k
        (ResidueField (G.left.presheaf.stalk (Scheme.pointOfSection η[G]))))) ∧
    Nonempty (GrpObj.lie G ≃
      {q : Spec (.of (DualNumber k)) ⟶ G.left //
        q ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ∧
          Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ q =
            (η[G] : 𝟙_ _ ⟶ G).left}) ∧
    (∀ (H : Over (Spec (.of k))) [GrpObj H] (α : G ⟶ H), η[G] ≫ α = η[H] →
      ∃ h : α.left (Scheme.pointOfSection η[G]) = Scheme.pointOfSection η[H],
        ((Scheme.tangentSpaceCongr h).toLinearMap ∘ₗ
            Scheme.Hom.differential α (Scheme.pointOfSection η[G]) :
            GrpObj.lie G →ₗ[k] GrpObj.lie H) =
          (Scheme.tangentSpaceCongr h).toLinearMap ∘ₗ
            (Scheme.Hom.cotangentMap α (Scheme.pointOfSection η[G])).dualMap) ∧
    ∀ (d : ℕ) [SmoothOfRelativeDimension d G.hom], Module.finrank k (GrpObj.lie G) = d :=
  ⟨⟨rfl, Scheme.surjective_algebraMap_residueField_pointOfSection η[G]⟩,
    ⟨Scheme.tangentSpaceEquivDualNumberPoints η[G]⟩,
    fun _ _ α hα => ⟨left_pointOfSection_one α hα, rfl⟩,
    fun d _ => Scheme.finrank_tangentSpace_of_smoothOfRelativeDimension d η[G]⟩

end AlgebraicGeometry
