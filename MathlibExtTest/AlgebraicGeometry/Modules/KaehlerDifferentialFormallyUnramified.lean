/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialFormallyUnramified

/-!
# Tests for relative differentials over a formally unramified extension of the base
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.KaehlerDifferentialFormallyUnramified

open CategoryTheory _root_.AlgebraicGeometry

universe u

/-- For a scheme over `K = R[1/π]`, its differentials over `R` are its differentials over `K`. -/
example (R : Type u) [CommRing R] (π : R) (X : Scheme.{u})
    (g : X ⟶ Spec (.of (Localization.Away π))) :
    Nonempty ((g ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away π)))).kaehler ≅
      g.kaehler) :=
  ⟨Scheme.Hom.kaehlerIsoOfFormallyUnramified R g⟩

/-- The same over the fraction field of a domain, which is a localization. -/
example (R : Type u) [CommRing R] [IsDomain R] (X : Scheme.{u})
    (g : X ⟶ Spec (.of (FractionRing R))) :
    Nonempty ((g ≫ Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).kaehler ≅
      g.kaehler) :=
  ⟨Scheme.Hom.kaehlerIsoOfFormallyUnramified R g⟩

/-- A derivation killing `R` kills a formally unramified `R`-algebra mapping to its source. -/
example (R K B M : Type u) [CommRing R] [CommRing K] [Algebra R K]
    [Algebra.FormallyUnramified R K] [CommRing B] [AddCommGroup M] [Module B M] (ψ : K →+* B)
    (d : Derivation ℤ B M) (hR : ∀ r : R, d (ψ (algebraMap R K r)) = 0) (a : K) :
    d (ψ a) = 0 :=
  Algebra.FormallyUnramified.map_eq_zero_of_leibniz ψ d.toLinearMap.toAddMonoidHom
    (fun a b ↦ by simp) hR a

/-- The isomorphism is the canonical one: it sends `d s` to `d s`. -/
example (R : Type u) [CommRing R] (π : R) (X : Scheme.{u})
    (g : X ⟶ Spec (.of (Localization.Away π))) {U : X.Opens} (s : Γ(X, U)) :
    (Scheme.Hom.kaehlerIsoOfFormallyUnramified R g).hom.val.app (Opposite.op U)
      ((g ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away π)))).kaehlerDerivation.d
        (X := Opposite.op U) s) =
      g.kaehlerDerivation.d (X := Opposite.op U) s :=
  Scheme.Hom.kaehlerIsoOfFormallyUnramified_hom_d R g s

end MathlibExtTest.AlgebraicGeometry.KaehlerDifferentialFormallyUnramified
