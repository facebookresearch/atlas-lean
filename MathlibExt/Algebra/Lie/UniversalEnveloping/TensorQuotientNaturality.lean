/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.TensorQuotientNaturality
public import MathlibExt.Algebra.Lie.UniversalEnveloping.TensorQuotientCompatibility

/-!
# Joint coefficient naturality for enveloping tensor quotients and bilinear descent

Both coefficient maps act on the actual coproduct tensor modules and preserve the quotient
equivalence squares. Bilinear coefficient change is constructed by native tensor lifting,
precomposition in the two factors and postcomposition in the target. Its vanishing and
descent equations follow from the original maps; no resulting square is assumed.
-/

@[expose] public section
noncomputable section

universe u v w w' w'' w3 w4 w5

open scoped TensorProduct

namespace TensorProduct.LieModule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
  {Q : Type w3} [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q]

/-- Both quotient coefficient maps act linearly on the actual coproduct tensor modules. -/
def envelopingQuotientTensorMap (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h) :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (P ⧸ S'))
      (LieModule.universalEnvelopingAction R L (Q ⧸ T'))
    (M ⧸ S) ⊗[R] (N ⧸ T) →ₗ[UniversalEnvelopingAlgebra R L]
      (P ⧸ S') ⊗[R] (Q ⧸ T') := by
  rw [LieModule.tensorModule_eq R L, LieModule.tensorModule_eq R L]
  exact LieModuleHom.toUniversalEnvelopingLinearMap
    (map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh))

/-- The actual enveloping quotient tensor equivalences commute with both coefficient maps. -/
theorem envelopingQuotientTensorEquiv_naturality (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h) :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (P ⧸ S'))
      (LieModule.universalEnvelopingAction R L (Q ⧸ T'))
    letI := LieModule.universalEnvelopingModule R L ((M ⊗[R] N) ⧸ quotientRelations S T)
    letI := LieModule.universalEnvelopingModule R L ((P ⊗[R] Q) ⧸ quotientRelations S' T')
    (LieModuleHom.toUniversalEnvelopingLinearMap
      (LieSubmodule.mapQ (quotientRelations S T) (quotientRelations S' T') (map g h)
        (quotientRelations_le_comap g h S T S' T' hg hh))).comp
          (envelopingQuotientTensorEquiv S T).toLinearMap =
      (envelopingQuotientTensorEquiv S' T').toLinearMap.comp
        (envelopingQuotientTensorMap g h S T S' T' hg hh) := by
  rw [LieModule.tensorModule_eq R L, LieModule.tensorModule_eq R L]
  apply LinearMap.ext
  intro x
  exact LieModuleHom.congr_fun (quotientTensorEquiv_naturality g h S T S' T' hg hh) x

/-- The inverse enveloping comparisons satisfy the same joint coefficient naturality. -/
theorem envelopingQuotientTensorEquiv_symm_naturality
    (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h) :
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (M ⧸ S))
      (LieModule.universalEnvelopingAction R L (N ⧸ T))
    letI := Bialgebra.tensorModule (LieModule.universalEnvelopingAction R L (P ⧸ S'))
      (LieModule.universalEnvelopingAction R L (Q ⧸ T'))
    letI := LieModule.universalEnvelopingModule R L ((M ⊗[R] N) ⧸ quotientRelations S T)
    letI := LieModule.universalEnvelopingModule R L ((P ⊗[R] Q) ⧸ quotientRelations S' T')
    (envelopingQuotientTensorEquiv S' T').symm.toLinearMap.comp
        (LieModuleHom.toUniversalEnvelopingLinearMap
          (LieSubmodule.mapQ (quotientRelations S T) (quotientRelations S' T') (map g h)
            (quotientRelations_le_comap g h S T S' T' hg hh))) =
      (envelopingQuotientTensorMap g h S T S' T' hg hh).comp
        (envelopingQuotientTensorEquiv S T).symm.toLinearMap := by
  rw [LieModule.tensorModule_eq R L, LieModule.tensorModule_eq R L]
  apply LinearMap.ext
  intro x
  exact LieModuleHom.congr_fun (quotientTensorEquiv_symm_naturality g h S T S' T' hg hh) x

section BilinearCoefficients

variable {V : Type w4} [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  {W : Type w5} [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]

/-- Bilinear coefficient change is tensor precomposition followed by target
postcomposition. -/
def bilinearCoefficientMap (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q) (k : V →ₗ⁅R,L⁆ W)
    (b : P →ₗ⁅R,L⁆ Q →ₗ[R] V) : M →ₗ⁅R,L⁆ N →ₗ[R] W :=
  (TensorProduct.LieModule.liftLie R L M N W).symm
    ((k.comp (TensorProduct.LieModule.liftLie R L P Q V b)).comp (map g h))

/-- Canonical coefficient change retains the original bilinear values in both changed factors. -/
theorem bilinearCoefficientMap_apply (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (k : V →ₗ⁅R,L⁆ W) (b : P →ₗ⁅R,L⁆ Q →ₗ[R] V) (m : M) (n : N) :
    bilinearCoefficientMap g h k b m n = k (b (g m) (h n)) := by
  have H := LieModuleHom.congr_fun
    ((TensorProduct.LieModule.liftLie R L M N W).apply_symm_apply
      ((k.comp (TensorProduct.LieModule.liftLie R L P Q V b)).comp (map g h))) (m ⊗ₜ[R] n)
  rw [TensorProduct.LieModule.liftLie_apply] at H
  change bilinearCoefficientMap g h k b m n = _ at H
  simpa only [LieModuleHom.comp_apply, map_tmul, TensorProduct.LieModule.liftLie_apply] using H

/-- Original target vanishing and submodule-preserving coefficient maps imply source vanishing. -/
theorem bilinearCoefficientMap_vanishes (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (k : V →ₗ⁅R,L⁆ W) (b : P →ₗ⁅R,L⁆ Q →ₗ[R] V)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h)
    (hbS : ∀ p ∈ S', ∀ q, b p q = 0) (hbT : ∀ p, ∀ q ∈ T', b p q = 0) :
    (∀ m ∈ S, ∀ n, bilinearCoefficientMap g h k b m n = 0) ∧
      (∀ m, ∀ n ∈ T, bilinearCoefficientMap g h k b m n = 0) := by
  constructor
  · intro m hm n
    rw [bilinearCoefficientMap_apply, hbS (g m) (hg hm) (h n), map_zero]
  · intro m n hn
    rw [bilinearCoefficientMap_apply, hbT (g m) (h n) (hh hn), map_zero]

/-- Bilinear descent commutes with both actual factor changes and target postcomposition. -/
theorem bilinearQuotientDesc_coefficient_naturality
    (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q) (k : V →ₗ⁅R,L⁆ W)
    (b : P →ₗ⁅R,L⁆ Q →ₗ[R] V)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h)
    (hbS : ∀ p ∈ S', ∀ q, b p q = 0) (hbT : ∀ p, ∀ q ∈ T', b p q = 0) :
    let hv := bilinearCoefficientMap_vanishes g h k b S T S' T' hg hh hbS hbT
    bilinearQuotientDesc S T (bilinearCoefficientMap g h k b) hv.1 hv.2 =
      (k.comp (bilinearQuotientDesc S' T' b hbS hbT)).comp
        (map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh)) := by
  apply LieModuleHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul qm qn =>
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S qm
    obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T qn
    simp only [bilinearQuotientDesc_tmul_mk, bilinearCoefficientMap_apply,
      LieModuleHom.comp_apply, map_tmul, LieSubmodule.mapQ_mk]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Pullback, and hence the quotient Hom equivalence, is natural in all coefficient maps. -/
theorem bilinearQuotientPullback_coefficient_naturality
    (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q) (k : V →ₗ⁅R,L⁆ W)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (d : (P ⧸ S') ⊗[R] (Q ⧸ T') →ₗ⁅R,L⁆ V)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h) :
    bilinearQuotientPullback S T ((k.comp d).comp
      (map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh))) =
        bilinearCoefficientMap g h k (bilinearQuotientPullback S' T' d) := by
  apply LieModuleHom.ext
  intro m
  apply LinearMap.ext
  intro n
  simp only [bilinearQuotientPullback_apply, bilinearCoefficientMap_apply,
    LieModuleHom.comp_apply, map_tmul, LieSubmodule.mapQ_mk]

end BilinearCoefficients

end TensorProduct.LieModule
