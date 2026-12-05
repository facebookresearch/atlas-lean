/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NeronModelBaseChangeHom

/-!
# The extension of a homomorphism to Néron models is a homomorphism

Let `M` and `N` be Néron models over `R` of group objects `A` and `B` over `Spec K`, with group
laws on `M.model` and `N.model` extending those of `A` and `B`. A homomorphism `u : A ⟶ B`
extends to the morphism `M.map N u : M.model ⟶ N.model` by the Néron mapping property; this file
proves that the extension is a homomorphism of group objects:

* `NeronModel.isMonHom_map`.

It specializes `NeronModel.isMonHom_of_isMonHom_map`: the generic fibre of `M.map N u` is `u`
through the identifications `M.genericIso` and `N.genericIso`, which are homomorphisms.

Reference: M. Raynaud, *Hauteurs et isogénies*, in *Séminaire sur les pinceaux arithmétiques :
la conjecture de Mordell*, Exposé VII, Astérisque 127 (1985), 199–234,
http://www.numdam.org/item/AST_1985__127__199_0/: §1.1, p. 201 (the extension
`u : 𝒜 → ℬ` of an isogeny `u_K` to Néron models).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NeronModels

open CategoryTheory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SemistableModels

universe u

namespace NeronModel

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B]

/-- **The extension of a homomorphism to Néron models is a homomorphism.** Let `M` and `N` be
Néron models over `R` of group objects `A` and `B` over `Spec K`, and let `gM`, `gN` be group
object structures on `M.model` and `N.model` for which `M.genericIso` and `N.genericIso` are
homomorphisms (for instance `NeronModel.grpObj`, by `NeronModel.isMonHom_genericIso_grpObj`).
For every homomorphism `u : A ⟶ B` of group objects, its extension `M.map N u` given by the Néron
mapping property is a homomorphism of group objects. This specializes
`NeronModel.isMonHom_of_isMonHom_map`.

This is the statement that the extension `u : 𝒜 → ℬ` of an isogeny `u_K` to Néron models is a
morphism of group schemes, Raynaud, *Hauteurs et isogénies*, §1.1, p. 201; here `R` is any domain
with fraction field `K`, the Néron models are locally of finite type (`NeronModel`), and `u` is
any homomorphism of group objects. -/
theorem isMonHom_map (M : NeronModel R K A) (N : NeronModel R K B) (u : A ⟶ B) [IsMonHom u]
    (gM : GrpObj M.model) (hM : letI := gM; IsMonHom M.genericIso.hom) (gN : GrpObj N.model)
    (hN : letI := gN; IsMonHom N.genericIso.hom) :
    letI := gM; letI := gN
    IsMonHom (M.map N u) := by
  let := gM; let := gN
  have : IsMonHom N.genericIso.hom := hN
  apply N.isMonHom_of_isMonHom_map
  have e : (genericFunctor R K).map (M.map N u) =
      M.genericIso.hom ≫ u ≫ N.genericIso.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact M.map_generic N u
  rw [e]
  have : IsMonHom M.genericIso.hom := hM
  have : IsMonHom N.genericIso.inv := instIsMonHomInvOfHom N.genericIso
  have : IsMonHom (u ≫ N.genericIso.inv) := instIsMonHomComp u N.genericIso.inv
  exact instIsMonHomComp M.genericIso.hom (u ≫ N.genericIso.inv)

end NeronModel

end MathlibExt.AlgebraicGeometry.NeronModels
