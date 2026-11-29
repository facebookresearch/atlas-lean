/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialSpec
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Unramified.Basic

/-!
# Relative differentials over a formally unramified extension of the base

* `Algebra.FormallyUnramified.map_eq_zero_of_leibniz`: if `K` is formally unramified over `R`, an
  additive map
  `d : B →+ M` satisfying the Leibniz rule and killing the image of `R` under a ring map
  `K →+* B` kills the image of `K` (it gives an `R`-derivation of `K`, and `Ω[K⁄R] = 0`);
* `AlgebraicGeometry.Scheme.Hom.derivationEquivOfFormallyUnramified`: for `g : X ⟶ Spec K`, the
  derivations of `𝒪_X` vanishing on `R` (through `Spec K ⟶ Spec R`) are those vanishing on `K`;
* `AlgebraicGeometry.Scheme.Hom.kaehlerIsoOfFormallyUnramified`: hence the sheaf of relative
  differentials of `X` over `R` is the sheaf of relative differentials of `X` over `K`, by the
  universal property `Scheme.Hom.kaehlerHomEquiv`.

For a discrete valuation ring `R` with uniformizer `π` and `K = R[1/π]`, this compares the
differentials of a scheme over `K` (such as the generic fibre of a scheme over `R`, an open
subscheme) over `R` and over `K`. It is not the base change of relative differentials along an
arbitrary ring map, which needs pullbacks of modules.

Reference: the Stacks project, Algebra, Lemma 10.131.7 (Tag 00RS), for the exact sequence
`C ⊗_B Ω_{B/A} → Ω_{C/A} → Ω_{C/B} → 0`, of which this is the case `Ω_{B/A} = 0`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

/-- Let `K` be formally unramified over `R`, `ψ : K →+* B` a ring map and `d : B →+ M` an additive
map to a `B`-module satisfying the Leibniz rule and killing the image of `R`. Then `d` kills the
image of `K`: `a ↦ d (ψ a)` is an `R`-derivation of `K`, and `Ω[K⁄R] = 0`. -/
lemma Algebra.FormallyUnramified.map_eq_zero_of_leibniz {R K B M : Type*} [CommRing R]
    [CommRing K] [Algebra R K]
    [Algebra.FormallyUnramified R K] [CommRing B] [AddCommGroup M] [Module B M] (ψ : K →+* B)
    (d : B →+ M) (hmul : ∀ a b, d (a * b) = a • d b + b • d a)
    (hR : ∀ r : R, d (ψ (algebraMap R K r)) = 0) (a : K) : d (ψ a) = 0 := by
  let _ : Module K M := Module.compHom M ψ
  let _ : Module R M := Module.compHom M (ψ.comp (algebraMap R K))
  have : IsScalarTower R K M := ⟨fun r k m ↦ by
    change ψ (r • k) • m = ψ (algebraMap R K r) • ψ k • m
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let D : Derivation R K M :=
    { toFun := fun a ↦ d (ψ a)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun r a ↦ by
        change d (ψ (r • a)) = ψ (algebraMap R K r) • d (ψ a)
        rw [Algebra.smul_def, map_mul, hmul, hR, smul_zero, add_zero]
      map_one_eq_zero' := by
        change d (ψ 1) = 0
        simpa using hR 1
      leibniz' := fun a b ↦ by
        change d (ψ (a * b)) = ψ a • d (ψ b) + ψ b • d (ψ a)
        rw [map_mul, hmul] }
  change D a = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D,
    Subsingleton.elim (KaehlerDifferential.D R K a) 0,
    map_zero]

namespace AlgebraicGeometry.Scheme.Hom

variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] {X : Scheme.{u}}
  (g : X ⟶ Spec (.of K))

/-- For `g : X ⟶ Spec K` and a ring map `R → K`, the constants of `g ≫ Spec K ⟶ Spec R` on an open
`U` are those of `g` precomposed with `R → K`. -/
lemma constToPresheaf_comp_Spec_map_app (U : X.Opens) :
    (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))).constToPresheaf.app (op U) =
      CommRingCat.ofHom (algebraMap R K) ≫ g.constToPresheaf.app (op U) := by
  simp only [constToPresheaf, comp_appLE]
  erw [ΓSpecIso_inv_naturality_assoc]
  rfl

variable [Algebra.FormallyUnramified R K]

/-- For `R → K` formally unramified and `g : X ⟶ Spec K`, the derivations of `𝒪_X` vanishing on
`R` (through `g ≫ Spec K ⟶ Spec R`) are the derivations vanishing on `K`. -/
noncomputable def derivationEquivOfFormallyUnramified
    (M : PresheafOfModulesOfCommRing.{u} X.presheaf) :
    M.Derivation' (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))).constToPresheaf ≃
      M.Derivation' g.constToPresheaf where
  toFun D :=
    { d := D.d
      d_mul := D.d_mul
      d_map := D.d_map
      d_app := fun {U} a ↦ Algebra.FormallyUnramified.map_eq_zero_of_leibniz (R := R) (K := K)
        (show K →+* _ from (g.constToPresheaf.app U).hom) D.d D.d_mul (fun r ↦ by
          have h := D.d_app (X := U) r
          rwa [constToPresheaf_comp_Spec_map_app] at h) a }
  invFun D :=
    { d := D.d
      d_mul := D.d_mul
      d_map := D.d_map
      d_app := fun {U} r ↦ by
        rw [constToPresheaf_comp_Spec_map_app]
        exact D.d_app _ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- (Implementation) The morphism from the differentials of `X` over `R` to those over `K`,
induced by the universal derivation of `g`, which vanishes on `R`. -/
noncomputable def kaehlerOfFormallyUnramifiedHom :
    (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))).kaehler ⟶ g.kaehler :=
  (kaehlerHomEquiv _ g.kaehler).symm
    ((derivationEquivOfFormallyUnramified g _).symm g.kaehlerDerivation)

/-- (Implementation) The morphism from the differentials of `X` over `K` to those over `R`,
induced by the universal derivation over `R`, which vanishes on `K`. -/
noncomputable def kaehlerOfFormallyUnramifiedInv :
    g.kaehler ⟶ (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))).kaehler :=
  (kaehlerHomEquiv g _).symm
    (derivationEquivOfFormallyUnramified g _
      (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))).kaehlerDerivation)

/-- `kaehlerOfFormallyUnramifiedHom g` sends `d s` to `d s`. -/
lemma kaehlerOfFormallyUnramifiedHom_d {U : X.Opens} (s : Γ(X, U)) :
    (kaehlerOfFormallyUnramifiedHom (R := R) g).val.app (op U)
      ((g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))).kaehlerDerivation.d (X := op U) s) =
      g.kaehlerDerivation.d (X := op U) s := by
  rw [kaehlerOfFormallyUnramifiedHom, kaehlerHomEquiv_symm_d]
  rfl

/-- `kaehlerOfFormallyUnramifiedInv g` sends `d s` to `d s`. -/
lemma kaehlerOfFormallyUnramifiedInv_d {U : X.Opens} (s : Γ(X, U)) :
    (kaehlerOfFormallyUnramifiedInv (R := R) g).val.app (op U)
      (g.kaehlerDerivation.d (X := op U) s) =
      (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))).kaehlerDerivation.d
        (X := op U) s := by
  rw [kaehlerOfFormallyUnramifiedInv, kaehlerHomEquiv_symm_d]
  rfl

/-- **Relative differentials over a formally unramified extension of the base.** For `R → K`
formally unramified and `g : X ⟶ Spec K`, the sheaf of relative differentials of `X` over `R`
(through `g ≫ Spec K ⟶ Spec R`) is the sheaf of relative differentials of `X` over `K`; the
isomorphism sends `d s` to `d s` (`kaehlerOfFormallyUnramifiedHom_d`). -/
noncomputable def kaehlerIsoOfFormallyUnramified :
    (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))).kaehler ≅ g.kaehler where
  hom := kaehlerOfFormallyUnramifiedHom g
  inv := kaehlerOfFormallyUnramifiedInv g
  hom_inv_id := by
    apply kaehler_hom_ext
    intro U s
    change (kaehlerOfFormallyUnramifiedInv (R := R) g).val.app (op U)
      ((kaehlerOfFormallyUnramifiedHom (R := R) g).val.app (op U) _) = _
    rw [kaehlerOfFormallyUnramifiedHom_d, kaehlerOfFormallyUnramifiedInv_d]
    rfl
  inv_hom_id := by
    apply kaehler_hom_ext g
    intro U s
    change (kaehlerOfFormallyUnramifiedHom (R := R) g).val.app (op U)
      ((kaehlerOfFormallyUnramifiedInv (R := R) g).val.app (op U) _) = _
    rw [kaehlerOfFormallyUnramifiedInv_d, kaehlerOfFormallyUnramifiedHom_d]
    rfl

end AlgebraicGeometry.Scheme.Hom
