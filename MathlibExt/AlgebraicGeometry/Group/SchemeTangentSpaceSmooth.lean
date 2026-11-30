/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpace
public import MathlibExt.RingTheory.LocalRing.CotangentSpaceKaehler
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The tangent space of a smooth scheme at a rational point

For a scheme `X` smooth of relative dimension `d` over a field `k` and a `k`-point `p` of `X`, the
tangent space of `X` at `p` has dimension `d` over `k`.

Near `p`, `X` is `Spec A` for a standard smooth `k`-algebra `A` of relative dimension `d`, whose
Kähler differentials are free of rank `d`; the stalk at `p` is a localization of `A`, so its
differentials are those of `A` base-changed, and the cotangent space at the `k`-point is their
fibre (`IsLocalRing.finrank_cotangentSpace_eq_finrank_tensorKaehler`).

## Main results

* `AlgebraicGeometry.Scheme.finrank_tangentSpace_of_smoothOfRelativeDimension`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits IsLocalRing KaehlerDifferential TensorProduct

namespace AlgebraicGeometry

universe u

attribute [local instance] Scheme.stalkAlgebra

variable {k : Type u} [Field k]

-- At a `k`-point of a `k`-scheme, the residue field of the stalk is `k`.
theorem Scheme.surjective_algebraMap_residueField_pointOfSection {X : Over (Spec (.of k))}
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Function.Surjective
      (algebraMap k (ResidueField (X.left.presheaf.stalk (Scheme.pointOfSection p)))) := by
  let pt : PrimeSpectrum k := IsLocalRing.closedPoint k
  have hsurj : Function.Surjective (Scheme.stalkAlgebraMap (𝟙_ (Over (Spec (.of k)))) pt) := by
    have hb : Function.Bijective (algebraMap k (Localization.AtPrime pt.asIdeal)) :=
      IsField.localization_map_bijective (M := pt.asIdeal.primeCompl)
        (fun h => h pt.asIdeal.zero_mem) (Field.toIsField k)
    have heq : Scheme.stalkAlgebraMap (𝟙_ (Over (Spec (.of k)))) pt =
        (Spec.stalkIso (.of k) pt).inv.hom.comp (algebraMap k _) := by
      have := Spec.algebraMap_stalkIso_inv (R := .of k) pt
      unfold Scheme.stalkAlgebraMap
      rw [Over.tensorUnit_hom, Scheme.Hom.id_appTop, Category.id_comp]
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ pt trivial).hom = _
      rw [← this]
      rfl
    rw [heq]
    exact (Spec.stalkIso (.of k) pt).commRingCatIsoToRingEquiv.symm.surjective.comp hb.2
  intro u
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective u
  obtain ⟨c, hc⟩ := hsurj ((p.left.stalkMap pt).hom r)
  refine ⟨c, ?_⟩
  have hcomp : (p.left.stalkMap pt).hom (algebraMap k _ c) =
      Scheme.stalkAlgebraMap (𝟙_ (Over (Spec (.of k)))) pt c :=
    DFunLike.congr_fun (Scheme.stalkMap_comp_stalkAlgebraMap p pt) c
  rw [IsScalarTower.algebraMap_apply k (X.left.presheaf.stalk (Scheme.pointOfSection p))
    (ResidueField _), eq_comm, ← sub_eq_zero]
  change IsLocalRing.residue _ r - IsLocalRing.residue _ (algebraMap k _ c) = 0
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := hu.map (p.left.stalkMap pt).hom
  erw [map_sub, hcomp, ← hc, sub_self] at this
  have h0 := this.map (Spec.stalkIso (.of k) pt).hom.hom
  rw [map_zero] at h0
  exact not_isUnit_zero h0

-- The tangent space of a `k`-scheme smooth of relative dimension `d` at a `k`-point has
-- dimension `d`.
theorem Scheme.finrank_tangentSpace_of_smoothOfRelativeDimension {X : Over (Spec (.of k))}
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Module.finrank k (Scheme.tangentSpace X (Scheme.pointOfSection p)) = d := by
  set x := Scheme.pointOfSection p
  rw [Subspace.dual_finrank_eq, IsLocalRing.finrank_cotangentSpace_eq_finrank_tensorKaehler
    (Scheme.surjective_algebraMap_residueField_pointOfSection p)]
  obtain ⟨U, hU, V, hV, hxV, e, hsm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := X.hom) x
  obtain rfl : U = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    rw [Subsingleton.elim y (X.hom.base x)]
    exact e hxV
  -- the coordinate ring `A = Γ(V)` as a standard smooth `k`-algebra of relative dimension `d`
  let A := Γ(X.left, V)
  let φ : k →+* A := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ V e).hom
  let _ : Algebra k A := φ.toAlgebra
  have hsmA : Algebra.IsStandardSmoothOfRelativeDimension d k A := by
    have h := hsm.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
    exact RingHom.IsStandardSmoothOfRelativeDimension.toAlgebra d h
  -- the stalk as a localization of `A`
  let S := X.left.presheaf.stalk x
  let _ : Algebra A S := TopCat.Presheaf.algebra_section_stalk X.left.presheaf ⟨x, hxV⟩
  have hloc := hV.isLocalization_stalk ⟨x, hxV⟩
  have _ : Algebra.FormallyEtale A S :=
    Algebra.FormallyEtale.of_isLocalization (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
  have hcat : X.hom.appTop ≫ X.left.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _) =
      X.hom.appLE ⊤ V e ≫ X.left.presheaf.germ V x hxV := by
    rw [← TopCat.Presheaf.germ_res X.left.presheaf (homOfLE le_top) x hxV, ← Category.assoc]
    change X.hom.app ⊤ ≫ _ ≫ _ = _
    rw [Scheme.Hom.app_eq_appLE]
    erw [Scheme.Hom.appLE_map_assoc]
  have _ : IsScalarTower k A S := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change (Scheme.stalkAlgebraMap X x) c = (X.left.presheaf.germ V x hxV).hom (φ c)
    unfold Scheme.stalkAlgebraMap
    have := congrArg (fun F => F.hom c) (congrArg (fun G => (Scheme.ΓSpecIso (.of k)).inv ≫ G) hcat)
    exact this
  have _ : Nontrivial A := RingHom.domain_nontrivial (algebraMap A S)
  have _ : Algebra.IsStandardSmooth k A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have _ : Module.Free A Ω[A⁄k] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  -- `κ ⊗_S Ω_{S/k} ≃ κ ⊗_A Ω_{A/k}`, free of rank `d`
  let e1 := tensorKaehlerEquivOfFormallyEtale k A S
  let e2 : ResidueField S ⊗[S] Ω[S⁄k] ≃ₗ[ResidueField S] ResidueField S ⊗[A] Ω[A⁄k] :=
    (LinearEquiv.baseChange S (ResidueField S) _ _ e1.symm).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A S (ResidueField S) (ResidueField S)
        Ω[A⁄k])
  rw [e2.finrank_eq, Module.finrank_baseChange,
    Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d)]

end AlgebraicGeometry
