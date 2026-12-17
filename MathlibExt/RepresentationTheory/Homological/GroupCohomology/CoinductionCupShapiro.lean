/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.CoindTensorNaturality
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductNaturality
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# **Original cup products and actual coinduction Shapiro maps**

For every subgroup \(H\le G\), the original tensor projection and tensor pairing satisfy
their native adjunction counit equations. The existing group-cohomology map composition
and Shapiro characteristic therefore identify their cohomology maps with the original
restricted tensor coefficient maps. Existing cup naturality gives mixed projection and
pointwise pairing compatibility with Shapiro in all ordinary degrees.
No cup, coinduction, or Shapiro construction is replaced.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)

/-- **The actual tensor projection cohomology map has its original restricted characteristic.**
Mapping \(p\) and then applying Shapiro equals the original group/coefficient map
induced by \(\sigma^{-1}\gg(1\otimes\varepsilon_B)\).

Source: derived here. -/
theorem coindTensorProjection_map_coindIso (A : Rep.{u} k G) (B : Rep.{u} k H) (n : ℕ) :
    map (MonoidHom.id G) (Rep.coindTensorProjection H A B) n ≫
        (coindIso (res H.subtype A ⊗ B) n).hom =
      map H.subtype (Rep.coindTensorProjectionAdjoint H A B) n := by
  rw [coindIso_hom_eq, ← map_comp, Rep.coindTensorProjection_counit]

/-- **The actual pointwise pairing cohomology map has its original restricted characteristic.**
Mapping \(m\) and then applying Shapiro equals the original group/coefficient map
induced by \(\sigma^{-1}\gg(\varepsilon_A\otimes\varepsilon_B)\).

Source: derived here. -/
theorem coindTensorPairing_map_coindIso (A B : Rep.{u} k H) (n : ℕ) :
    map (MonoidHom.id G) (Rep.coindTensorPairing H A B) n ≫ (coindIso (A ⊗ B) n).hom =
      map H.subtype (Rep.coindTensorPairingAdjoint H A B) n := by
  rw [coindIso_hom_eq, ← map_comp, Rep.coindTensorPairing_counit]

/-- **The original mixed cup product commutes with actual tensor projection and Shapiro.**
For degrees \(p,q\), cup followed by projection and Shapiro equals restriction of
the \(A\)-class, Shapiro of the coinduced \(B\)-class, and the original \(H\)-cup product.

Source: derived here. -/
@[reassoc]
theorem cup_coindTensorProjection_Shapiro (A : Rep.{u} k G) (B : Rep.{u} k H) (p q : ℕ) :
    cup G k A (coind H.subtype B) p q ≫
        map (MonoidHom.id G) (Rep.coindTensorProjection H A B) (p + q) ≫
        (coindIso (res H.subtype A ⊗ B) (p + q)).hom =
      (map H.subtype (𝟙 (res H.subtype A)) p ⊗ₘ (coindIso B q).hom) ≫
        cup H k (res H.subtype A) B p q := by
  rw [coindTensorProjection_map_coindIso]
  simpa only [Rep.coindTensorProjectionAdjoint, coindIso_hom_eq] using
    cup_naturality_of_hom H.subtype (𝟙 (res H.subtype A))
      ((resCoindAdjunction.{u} k H.subtype).counit.app B) p q

/-- **The original coinduced cup pairing is multiplicative under the actual Shapiro maps.**
For degrees \(p,q\), cup of coinduced classes followed by pointwise pairing and Shapiro
equals the original cup of their two Shapiro classes.

Source: derived here. -/
@[reassoc]
theorem cup_coindTensorPairing_Shapiro (A B : Rep.{u} k H) (p q : ℕ) :
    cup G k (coind H.subtype A) (coind H.subtype B) p q ≫
        map (MonoidHom.id G) (Rep.coindTensorPairing H A B) (p + q) ≫
        (coindIso (A ⊗ B) (p + q)).hom =
      ((coindIso A p).hom ⊗ₘ (coindIso B q).hom) ≫ cup H k A B p q := by
  rw [coindTensorPairing_map_coindIso]
  simpa only [Rep.coindTensorPairingAdjoint, coindIso_hom_eq] using
    cup_naturality_of_hom H.subtype ((resCoindAdjunction.{u} k H.subtype).counit.app A)
      ((resCoindAdjunction.{u} k H.subtype).counit.app B) p q

end groupCohomology
