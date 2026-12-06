/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
public import MathlibExt.AlgebraicGeometry.RootsOfUnitySchemeRepresentable
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# Main's `μ_l` on the small étale site is represented by the scheme of `l`-th roots of unity

Let `X` be a scheme and `l : ℕ`. Main's sheaf `rootsSheaf X G l` on the small étale site of `X`
is the kernel of the `l`-th power map of `𝔾_m`, taken in the category of sheaves with Mathlib's
abelian structure. Its sections over an étale `X`-scheme `U`, read through Mathlib's evaluation
functor `(CategoryTheory.sheafSections X.smallEtaleTopology _).obj (op U)`, are the `l`-th roots of
unity in `Γ(U, ⊤)` (`rootsSheafSectionsEquiv`), compatibly with restriction
(`rootsSheafSectionsEquiv_map`). For `l ≥ 1` they are therefore the `X`-morphisms from `U` to the
scheme `μ_{l,X} = X ×_ℤ Spec ℤ[t]/(tˡ - 1)` of `l`-th roots of unity
(`rootsSheafSectionsEquivHom`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

-- Mathlib's evaluation of sheaves on the small étale site of `X` at an étale `X`-scheme `U`.
local macro "sec(" X:term ", " U:term ")" : term =>
  `((sheafSections (Scheme.smallEtaleTopology $X) (ModuleCat.{1} Scalar)).obj (op $U))

variable (X : Scheme.{0}) (G : MultiplicativeNormalization X) (l : ℕ)

/-- Evaluation of sheaves at an étale `X`-scheme `U`.

Deprecated in favour of Mathlib's `CategoryTheory.sheafSections`: use
`(sheafSections X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op U)`. -/
@[deprecated "use (sheafSections X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op U)"
  (since := "2026-12-01")]
abbrev sectionsFunctor (U : X.Etale) : Coefficients X ⥤ ModuleCat.{1} Scalar :=
  sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} Scalar) ⋙ (evaluation _ _).obj (op U)

/-- The sections of `rootsSheaf` over `U` are the kernel of the power map on units over `U`. -/
def rootsSheafSectionsIso (U : X.Etale) :
    sec(X, U).obj (rootsSheaf X G l) ≅
      ModuleCat.of Scalar (LinearMap.ker (sec(X, U).map (powerMap X G l)).hom) :=
  -- evaluation at `U` preserves the kernel, as the evaluation of presheaves does
  haveI : PreservesLimit (parallelPair (powerMap X G l) 0) sec(X, U) :=
    preservesLimit_of_natIso (F := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)) _
      (sheafSectionsNatIsoEvaluation (X := U) ..).symm
  PreservesKernel.iso sec(X, U) (powerMap X G l) ≪≫ ModuleCat.kernelIsoKer _

-- The sections of `rootsSheaf` over `U`, mapped into the units over `U`.
lemma rootsSheafSectionsIso_hom_apply (U : X.Etale) (s : sec(X, U).obj (rootsSheaf X G l)) :
    (((rootsSheafSectionsIso X G l U).hom s : _) : sec(X, U).obj (multiplicativeSheaf X G)) =
      (kernel.ι (powerMap X G l)).hom.app (op U) s := by
  have : PreservesLimit (parallelPair (powerMap X G l) 0) sec(X, U) :=
    preservesLimit_of_natIso (F := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)) _
      (sheafSectionsNatIsoEvaluation (X := U) ..).symm
  calc (((rootsSheafSectionsIso X G l U).hom s : _) : sec(X, U).obj (multiplicativeSheaf X G))
      = (ModuleCat.ofHom (LinearMap.ker (sec(X, U).map
          (powerMap X G l)).hom).subtype).hom ((ModuleCat.kernelIsoKer _).hom
            ((PreservesKernel.iso sec(X, U) (powerMap X G l)).hom s)) := rfl
    _ = (ModuleCat.ofHom (LinearMap.ker (sec(X, U).map
          (powerMap X G l)).hom).subtype).hom ((ModuleCat.kernelIsoKer _).hom
            ((kernelComparison (powerMap X G l) sec(X, U)).hom s)) := by
        rw [PreservesKernel.iso_hom]
    _ = (kernel.ι (sec(X, U).map (powerMap X G l))).hom
          ((kernelComparison (powerMap X G l) sec(X, U)).hom s) := by
        rw [← ModuleCat.kernelIsoKer_hom_ker_subtype]
        rfl
    _ = (sec(X, U).map (kernel.ι (powerMap X G l))).hom s := by
        rw [← kernelComparison_comp_ι]
        rfl

/-- The units over `U`, as the carrier of `𝔾_m`'s sections. -/
abbrev UnitsOver (U : X.Etale) : Type 1 := ULift.{1} (Additive (Γ(U.left, ⊤))ˣ)

/-- The unit underlying a section of `𝔾_m` over `U`. -/
def unitOf {U : X.Etale} (x : UnitsOver X U) : (Γ(U.left, ⊤))ˣ := Additive.toMul x.down

/-- The kernel of the power map on units over `U` is the group of `l`-th roots of unity. -/
def kerPowerMapEquiv (U : X.Etale) :
    LinearMap.ker (sec(X, U).map (powerMap X G l)).hom ≃ rootsOfUnity l Γ(U.left, ⊤) where
  toFun x := ⟨unitOf X x.1, by
    have hx : (ULift.up (Additive.ofMul (unitOf X x.1 ^ l)) : UnitsOver X U) = 0 := x.2
    rw [mem_rootsOfUnity]
    simpa [unitOf] using congrArg (fun y : UnitsOver X U => Additive.toMul y.down) hx⟩
  invFun ζ := ⟨(ULift.up (Additive.ofMul (ζ : (Γ(U.left, ⊤))ˣ)) : UnitsOver X U), by
    change (ULift.up (Additive.ofMul ((ζ : (Γ(U.left, ⊤))ˣ) ^ l)) : UnitsOver X U) = 0
    rw [(mem_rootsOfUnity l _).1 ζ.2]
    rfl⟩
  left_inv x := rfl
  right_inv ζ := rfl

/-- The sections of main's `μ_l` over an étale `X`-scheme `U` are the `l`-th roots of unity in
`Γ(U, ⊤)`. -/
def rootsSheafSectionsEquiv (U : X.Etale) :
    sec(X, U).obj (rootsSheaf X G l) ≃ rootsOfUnity l Γ(U.left, ⊤) :=
  (rootsSheafSectionsIso X G l U).toLinearEquiv.toEquiv.trans (kerPowerMapEquiv X G l U)

-- The root of unity of a section is its image in the units over `U`.
lemma coe_rootsSheafSectionsEquiv (U : X.Etale) (s : sec(X, U).obj (rootsSheaf X G l)) :
    ((rootsSheafSectionsEquiv X G l U s : (Γ(U.left, ⊤))ˣ)) =
      unitOf X ((kernel.ι (powerMap X G l)).hom.app (op U) s) := by
  change unitOf X (((rootsSheafSectionsIso X G l U).hom s : _) :
      sec(X, U).obj (multiplicativeSheaf X G)) = _
  rw [rootsSheafSectionsIso_hom_apply]

-- The identification is compatible with restriction along morphisms of étale `X`-schemes.
lemma rootsSheafSectionsEquiv_map {U V : X.Etale} (f : V ⟶ U)
    (s : sec(X, U).obj (rootsSheaf X G l)) :
    rootsSheafSectionsEquiv X G l V ((rootsSheaf X G l).obj.map f.op s) =
      restrictRootsOfUnity f.left.appTop.hom l (rootsSheafSectionsEquiv X G l U s) := by
  apply Subtype.ext
  apply Units.ext
  rw [restrictRootsOfUnity_coe_apply, coe_rootsSheafSectionsEquiv, coe_rootsSheafSectionsEquiv]
  erw [NatTrans.naturality_apply (kernel.ι (powerMap X G l)).hom f.op s]
  rfl

variable [NeZero l]

/-- **Main's `μ_l` is represented by the scheme of `l`-th roots of unity.** Let `X` be a scheme and
`l ≥ 1`. The sections over an étale `X`-scheme `U` of main's sheaf `rootsSheaf X G l` (the kernel
of the `l`-th power map of `𝔾_m` on the small étale site, for Mathlib's abelian structure on
sheaves) correspond to the `X`-morphisms from `U` to the scheme of `l`-th roots of unity
`μ_{l,X} = X ×_ℤ Spec ℤ[t]/(tˡ - 1)`, through the `l`-th roots of unity in `Γ(U, ⊤)`. -/
def rootsSheafSectionsEquivHom (U : X.Etale) :
    sec(X, U).obj (rootsSheaf X G l) ≃ ((Scheme.Etale.forget X).obj U ⟶ rootsOfUnityOver X l) :=
  (rootsSheafSectionsEquiv X G l U).trans (homEquivRootsOfUnity X l _).symm

end MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
