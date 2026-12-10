/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.Locus

/-!
# Étaleness at a prime through the fibres

* `Algebra.isEtaleAt_iff_isEtaleAt_fiber`: let `R → A → B` be ring maps with `B` flat and of
  finite presentation over `A`, and `r` a prime of `R`. Then `B` is étale over `A` at a prime `q`
  exactly when the fibre map `κ(r) ⊗[R] A → κ(r) ⊗[R] B` is étale at a prime `Q` of the fibre that
  contracts to `q`.

Both maps are flat and of finite presentation, the fibre map being a base change of `A → B`, so
each is étale at a prime exactly when it is unramified there. A map of finite type is unramified
at `q` exactly when `κ(q) ⊗ Ω` vanishes. The differentials of the fibre map are the base change of
`Ω[B⁄A]`, so its condition at `Q` reads `κ(Q) ⊗[B] Ω[B⁄A] = 0`, which holds exactly when
`κ(q) ⊗[B] Ω[B⁄A] = 0`, as `κ(Q)` is a field extension of `κ(q)`.

Reference: the Stacks project, Morphisms of Schemes, Lemma 29.37.15 (Tag 02GU); its equivalence of
conditions (1) and (2) for a flat morphism is the case `A = R`.
-/

public section

open TensorProduct

namespace Algebra

-- An algebra of finite type is unramified at a prime `q` exactly when `κ(q) ⊗ Ω` vanishes.
private theorem isUnramifiedAt_iff_subsingleton_residueField_tensor {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (q : Ideal B) [q.IsPrime] :
    Algebra.IsUnramifiedAt A q ↔ Subsingleton (q.ResidueField ⊗[B] Ω[B⁄A]) := by
  change (⟨q, ‹_›⟩ : PrimeSpectrum B) ∈ Algebra.unramifiedLocus A B ↔ _
  rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]

-- A flat algebra of finite presentation is étale at a prime exactly when it is unramified there.
private theorem isEtaleAt_iff_isUnramifiedAt_of_flat {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B] (q : Ideal B) [q.IsPrime] :
    Algebra.IsEtaleAt A q ↔ Algebra.IsUnramifiedAt A q :=
  ⟨fun _ => inferInstanceAs (Algebra.FormallyUnramified A (Localization.AtPrime q)),
    fun _ => Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q⟩

/-- **Étaleness at a prime through the fibres.** Let `R → A → B` be ring maps with `B` flat and of
finite presentation over `A`, `r` a prime of `R`, and `Q` a prime of the fibre `κ(r) ⊗[R] B` whose
contraction to `B` is `q`. Then `B` is étale over `A` at `q` if and only if the fibre map
`κ(r) ⊗[R] A → κ(r) ⊗[R] B` is étale at `Q`. This is the ring form, at one point, of the statement
that a flat morphism locally of finite presentation over a base is étale at a point of a fibre
exactly when its restriction to that fibre is; compare the Stacks project, Morphisms of Schemes,
Lemma 29.37.15 (Tag 02GU), whose equivalence of conditions (1) and (2) for a flat morphism is the
case `A = R`. -/
theorem isEtaleAt_iff_isEtaleAt_fiber {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.Flat A B] [Algebra.FinitePresentation A B]
    (r : Ideal R) [r.IsPrime] (q : Ideal B) [q.IsPrime]
    (Q : Ideal (r.Fiber B)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] r.Fiber B).toRingHom = q) :
    letI : Algebra (r.Fiber A) (r.Fiber B) :=
      (Algebra.TensorProduct.map (AlgHom.id R r.ResidueField)
        (IsScalarTower.toAlgHom R A B)).toRingHom.toAlgebra
    Algebra.IsEtaleAt A q ↔ Algebra.IsEtaleAt (r.Fiber A) Q := by
  let _ : Algebra (r.Fiber A) (r.Fiber B) :=
    (Algebra.TensorProduct.map (AlgHom.id R r.ResidueField)
      (IsScalarTower.toAlgHom R A B)).toRingHom.toAlgebra
  let _ : Algebra A (r.Fiber A) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra B (r.Fiber B) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra A (r.Fiber B) := ((algebraMap B (r.Fiber B)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B (r.Fiber B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (r.Fiber A) (r.Fiber B) := IsScalarTower.of_algebraMap_eq fun a => by
    change (1 : r.ResidueField) ⊗ₜ[R] algebraMap A B a =
      Algebra.TensorProduct.map (AlgHom.id R r.ResidueField) (IsScalarTower.toAlgHom R A B)
        ((1 : r.ResidueField) ⊗ₜ[R] a)
    simp
  have : IsScalarTower R (r.Fiber A) (r.Fiber B) := IsScalarTower.of_algebraMap_eq fun x =>
    ((Algebra.TensorProduct.map (AlgHom.id R r.ResidueField)
      (IsScalarTower.toAlgHom R A B)).commutes x).symm
  have : IsScalarTower r.ResidueField (r.Fiber A) (r.Fiber B) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change c ⊗ₜ[R] (1 : B) =
        Algebra.TensorProduct.map (AlgHom.id R r.ResidueField) (IsScalarTower.toAlgHom R A B)
          (c ⊗ₜ[R] (1 : A))
      simp
  have : IsScalarTower R A (r.Fiber B) := IsScalarTower.to₁₂₄ R A B (r.Fiber B)
  -- The fibre map is the base change of `A → B` along `A → κ(r) ⊗[R] A`.
  have hpush : Algebra.IsPushout A B (r.Fiber A) (r.Fiber B) :=
    (Algebra.IsPushout.comp_iff R A r.ResidueField (r.Fiber A) (T := B)
      (T' := r.Fiber B)).mp inferInstance
  have hpush' : Algebra.IsPushout A (r.Fiber A) B (r.Fiber B) := hpush.symm
  have : Module.Flat (r.Fiber A) (r.Fiber B) :=
    Module.Flat.isBaseChange A (r.Fiber A) B (r.Fiber B) hpush'.out
  have : Algebra.FinitePresentation (r.Fiber A) (r.Fiber B) :=
    Algebra.FinitePresentation.equiv (A := r.Fiber A ⊗[A] B)
      (Algebra.IsPushout.equiv A (r.Fiber A) B (r.Fiber B))
  rw [isEtaleAt_iff_isUnramifiedAt_of_flat, isEtaleAt_iff_isUnramifiedAt_of_flat,
    isUnramifiedAt_iff_subsingleton_residueField_tensor,
    isUnramifiedAt_iff_subsingleton_residueField_tensor]
  -- The residue field `κ(Q)` is an extension of `κ(q)`.
  let φ := Ideal.ResidueField.mapₐ q Q (IsScalarTower.toAlgHom B B (r.Fiber B)) hQ.symm
  let _ : Algebra q.ResidueField Q.ResidueField := φ.toRingHom.toAlgebra
  have : IsScalarTower B q.ResidueField Q.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun b => (φ.commutes b).symm
  let e₁ : Q.ResidueField ⊗[r.Fiber B] Ω[r.Fiber B⁄r.Fiber A] ≃ₗ[Q.ResidueField]
      Q.ResidueField ⊗[B] Ω[B⁄A] :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
        (KaehlerDifferential.tensorKaehlerEquiv A (r.Fiber A) B (r.Fiber B)).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange B (r.Fiber B) Q.ResidueField
        Q.ResidueField Ω[B⁄A]
  let e₂ : Q.ResidueField ⊗[q.ResidueField] (q.ResidueField ⊗[B] Ω[B⁄A]) ≃ₗ[Q.ResidueField]
      Q.ResidueField ⊗[B] Ω[B⁄A] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange B q.ResidueField Q.ResidueField
      Q.ResidueField Ω[B⁄A]
  rw [e₁.toEquiv.subsingleton_congr, ← e₂.toEquiv.subsingleton_congr,
    Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right q.ResidueField Q.ResidueField]

end Algebra
