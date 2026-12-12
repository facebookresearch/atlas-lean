/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.SemisimplifiedReductionKernel

open Matrix.GeneralLinearGroup

/-- Pulling back along a surjection keeps the underlying subspace of a subrepresentation. -/
example {k G Q W : Type} [Field k] [Monoid G] [Monoid Q] [AddCommGroup W] [Module k W]
    (ψ : Representation k Q W) {f : G →* Q} (hf : Function.Surjective f)
    (S : Subrepresentation (ψ.comp f)) :
    (Representation.subrepCompOrderIso ψ hf S).toSubmodule = S.toSubmodule :=
  rfl

/-- Under an intertwining linear equivalence `e`, a subrepresentation goes to its image. -/
example {k G W V : Type} [Field k] [Monoid G] [AddCommGroup W] [Module k W] [AddCommGroup V]
    [Module k V] {ψ : Representation k G W} {ψ' : Representation k G V} (e : W ≃ₗ[k] V)
    (he : ∀ g w, ψ' g (e w) = e (ψ g w)) (S : Subrepresentation ψ) :
    (Representation.subrepOrderIsoOfEquiv e he S).toSubmodule =
      S.toSubmodule.map (e : W →ₗ[k] V) :=
  rfl

/-- The inverse takes the preimage, the image under `e⁻¹`. -/
example {k G W V : Type} [Field k] [Monoid G] [AddCommGroup W] [Module k W] [AddCommGroup V]
    [Module k V] {ψ : Representation k G W} {ψ' : Representation k G V} (e : W ≃ₗ[k] V)
    (he : ∀ g w, ψ' g (e w) = e (ψ g w)) (T : Subrepresentation ψ') :
    ((Representation.subrepOrderIsoOfEquiv e he).symm T).toSubmodule =
      T.toSubmodule.map (e.symm : V →ₗ[k] W) :=
  rfl

/-- The semisimplified reduction with its kernel, specialized to the local ring `ℚ` and `n = 2`. -/
example {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℚ) :
    ∃ φ : G →* GL (Fin 2) (IsLocalRing.ResidueField ℚ),
      Representation.IsSemisimpleRepresentation
        ((stdRep (Fin 2) (IsLocalRing.ResidueField ℚ)).comp φ) ∧
      (∀ g, ((stdRep (Fin 2) (IsLocalRing.ResidueField ℚ)).comp φ g).charpoly =
        ((ρ g : Matrix (Fin 2) (Fin 2) ℚ).charpoly).map (IsLocalRing.residue ℚ)) ∧
      ∀ σ, (ρ σ : Matrix (Fin 2) (Fin 2) ℚ).map (IsLocalRing.residue ℚ) = 1 → φ σ = 1 :=
  exists_semisimple_reduction_ker_le ρ
