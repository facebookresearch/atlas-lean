/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrict

/-!
# The sheaf of relative differentials restricted to an open

For a scheme `X` over a ring `R` and an open immersion `j : Y ⟶ X`, there is a unique isomorphism
`j^* Ω_{X/R} ≅ Ω_{Y/R}` compatible with the universal derivations
(`AlgebraicGeometry.Scheme.Hom.existsUnique_kaehlerRestrictIso`), from main's
`AlgebraicGeometry.Scheme.Hom.kaehlerRestrictIso`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}

/-- **The sheaf of relative differentials restricted to an open.** Let `X` be a scheme over a ring
`R`, with structure morphism `f : X ⟶ Spec R`, and `j : Y ⟶ X` an open immersion, with `Y` over
`R` through `X`. There is a unique isomorphism of `𝒪_Y`-modules `j^* Ω_{X/R} ≅ Ω_{Y/R}` sending
`j^* d_{X/R}(s)` to `d_{Y/R}(j^♯ s)` for every section `s` of `𝒪_X` over the image `j(V)` of an open
`V ⊆ Y`. For an open subscheme `U ⊆ X` (`j = U.ι`) this is `Ω_{X/R}|_U = Ω_{U/R}` with
`d_{X/R}|_U = d_{U/R}`, and for an isomorphism of schemes `Y ≅ X` over `R` it identifies their
sheaves of relative differentials.

Source: the Stacks project, Lemma 29.33.3 (Tag 01US). -/
theorem existsUnique_kaehlerRestrictIso (f : X ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ X)
    [IsOpenImmersion j] :
    ∃! e : f.kaehler.restrict j ≅ (j ≫ f).kaehler, ∀ (V : Y.Opens) (s : Γ(X, j ''ᵁ V)),
      e.hom.val.app (op V) (f.kaehlerDerivation.d s) =
        (j ≫ f).kaehlerDerivation.d ((j.appIso V).hom s) := by
  refine ⟨f.kaehlerRestrictIso j, fun V s => f.kaehlerRestrictIso_hom_d j s, fun e he => ?_⟩
  have key : ∀ (V : Y.Opens) x, e.inv.val.app (op V) (e.hom.val.app (op V) x) = x := by
    intro V x
    have h := congrArg (fun φ : f.kaehler.restrict j ⟶ f.kaehler.restrict j =>
      φ.val.app (op V) x) e.hom_inv_id
    exact h
  have hinv : e.inv = (f.kaehlerRestrictIso j).inv := by
    refine kaehler_hom_ext (j ≫ f) fun V t => ?_
    rw [kaehlerRestrictIso_inv_d, ← key V (f.kaehlerDerivation.d ((j.appIso V).inv t)), he,
      Iso.inv_hom_id_apply]
  rw [← Iso.symm_symm_eq e, ← Iso.symm_symm_eq (f.kaehlerRestrictIso j)]
  exact congrArg Iso.symm (Iso.ext hinv)

end AlgebraicGeometry.Scheme.Hom
