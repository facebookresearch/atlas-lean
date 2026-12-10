/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundTensorHomAdjunction
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exact ground-injective Hom coefficients

The ground restriction of the left algebra module `Hom_k(N,I)` is the
actual represented ground Hom module. Consequently, when `I` is injective
as a ground module, the contravariant right-coefficient Hom functor is
exact. Faithful restriction of scalars reflects the resulting exact pairs.
No algebra action on `I` and no flatness or projectivity of `N` is needed.

An original monomorphism of right modules has actual Hom preimages:
injectivity extends the ground functional across its ground restriction.
This extension is used only as a preimage, with no chosen natural section.
All comparisons take place in the common carrier universe of the modules.
-/

@[expose] public section
noncomputable section

universe uk uA v

open CategoryTheory CategoryTheory.Limits Opposite MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  (I : ModuleCat.{max uk uA v} k)

/-- Ground restriction of the actual algebra Hom coefficient functor is
the native ground restriction followed by represented linear Hom. -/
def rightCoefficientHomGroundFunctorIso :
    rightCoefficientHomFunctor k A I ⋙ ModuleCat.restrictScalars (algebraMap k A) ≅
      (ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).op ⋙
        (linearYoneda k (ModuleCat.{max uk uA v} k)).obj I :=
  NatIso.ofComponents (fun N =>
    rightCoefficientHomGroundIso k A (unop N) I ≪≫
      (ModuleCat.homLinearEquiv (S := k) :
        ((ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).obj (unop N) ⟶ I) ≃ₗ[k]
          ((ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).obj (unop N) →ₗ[k] I))
        .symm.toModuleIso) (by
      intro N N' f
      apply ModuleCat.hom_ext
      ext h n
      rfl)

variable [Injective I]

/-- Ground injectivity preserves actual exact coefficient pairs, with
the original left algebra action retained after reflection. -/
theorem rightCoefficientHomFunctor_map_exact
    (S : ShortComplex ((ModuleCat.{max uk uA v} Aᵐᵒᵖ)ᵒᵖ)) (hS : S.Exact) :
    (S.map (rightCoefficientHomFunctor k A I)).Exact := by
  let H := rightCoefficientHomFunctor k A I
  let U := ModuleCat.restrictScalars (algebraMap k A)
  let G := (ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)).op ⋙
    (linearYoneda k (ModuleCat.{max uk uA v} k)).obj I
  let e : H ⋙ U ≅ G := rightCoefficientHomGroundFunctorIso k A I
  haveI : G.PreservesHomology := inferInstance
  have eS : S.map (H ⋙ U) ≅ S.map G :=
    ShortComplex.isoMk (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm
  apply Functor.reflects_exact_of_faithful U (S.map H)
  change (S.map (H ⋙ U)).Exact
  exact ShortComplex.exact_of_iso eS.symm (hS.map G)

/-- The exact contravariant Hom coefficient functor preserves native
homology when the target is injective over the ground ring. -/
instance rightCoefficientHomFunctor_injective_preservesHomology :
    (rightCoefficientHomFunctor k A I).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _
    (fun S hS => rightCoefficientHomFunctor_map_exact k A I S hS)

instance rightCoefficientHomFunctor_injective_preservesFiniteLimits :
    PreservesFiniteLimits (rightCoefficientHomFunctor k A I) := by
  have h := ((Functor.exact_tfae (rightCoefficientHomFunctor k A I)).out 2 4).mp
    (rightCoefficientHomFunctor_map_exact k A I)
  exact h.1

instance rightCoefficientHomFunctor_injective_preservesFiniteColimits :
    PreservesFiniteColimits (rightCoefficientHomFunctor k A I) := by
  have h := ((Functor.exact_tfae (rightCoefficientHomFunctor k A I)).out 2 4).mp
    (rightCoefficientHomFunctor_map_exact k A I)
  exact h.2

/-- A short exact sequence of right modules gives its actual reversed
short exact sequence of left Hom coefficients. -/
theorem rightCoefficientHom_map_shortExact
    (S : ShortComplex (ModuleCat.{max uk uA v} Aᵐᵒᵖ)) (hS : S.ShortExact) :
    (S.op.map (rightCoefficientHomFunctor k A I)).ShortExact := by
  letI := hS.mono_f
  letI := hS.epi_g
  have hs : S.op.ShortExact :=
    { exact := hS.exact.op
      mono_f := inferInstance
      epi_g := inferInstance }
  letI := hs.mono_f
  letI := hs.epi_g
  exact
    { exact := rightCoefficientHomFunctor_map_exact k A I S.op hs.exact
      mono_f := inferInstance
      epi_g := inferInstance }

/-- An actual ground-injective extension of a functional across an
original algebra monomorphism. The resulting carrier is the native Hom
coefficient module, with its stored algebra action unchanged. -/
def rightCoefficientHomExtend
    {N N' : ModuleCat.{max uk uA v} Aᵐᵒᵖ} (g : N ⟶ N') [Mono g]
    (f : rightCoefficientHom k A N I) : rightCoefficientHom k A N' I := by
  let U := ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)
  let g₀ : U.obj N ⟶ U.obj N' := U.map g
  let f₀ : U.obj N ⟶ I := ModuleCat.ofHom (show N →ₗ[k] I from f)
  exact (Injective.factorThru f₀ g₀).hom

/-- The extension is an earned preimage of the original coefficient
functional under actual Hom precomposition. -/
@[simp] theorem rightCoefficientHomPrecomp_extend
    {N N' : ModuleCat.{max uk uA v} Aᵐᵒᵖ} (g : N ⟶ N') [Mono g]
    (f : rightCoefficientHom k A N I) :
    (rightCoefficientHomPrecomp k A g I).hom
      (rightCoefficientHomExtend k A I g f) = f := by
  let U := ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)
  let g₀ : U.obj N ⟶ U.obj N' := U.map g
  let f₀ : U.obj N ⟶ I := ModuleCat.ofHom (show N →ₗ[k] I from f)
  apply LinearMap.ext
  intro n
  exact congrArg (fun h : U.obj N ⟶ I => h.hom n)
    (Injective.comp_factorThru f₀ g₀)

/-- Ground injectivity gives surjectivity of Hom precomposition across
every original right-module monomorphism. -/
theorem rightCoefficientHomPrecomp_surjective
    {N N' : ModuleCat.{max uk uA v} Aᵐᵒᵖ} (g : N ⟶ N') [Mono g] :
    Function.Surjective (rightCoefficientHomPrecomp k A g I) := by
  intro f
  exact ⟨rightCoefficientHomExtend k A I g f,
    rightCoefficientHomPrecomp_extend k A I g f⟩

end ModuleCat.BalancedTensor
