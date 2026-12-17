/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleTensor
public import MathlibExt.Algebra.Homology.CochainComplex.BoundedBimoduleCoefficientLaws

/-!
# Original bimodule coefficient maps on native bounded localizations

Finite left coefficients that are projective as right modules give the actual
derived tensor functors. Every original bimodule map induces a native lifted
natural transformation. Its value on the quotient of an original complex is
the original coefficient map conjugated by the earned lifting comparisons.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory MulOpposite

universe u

namespace CochainComplex.Bounded

variable {R S : Type u} [Ring R] [Ring S]
    {E E' E'' : Type u} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup E'']
    [Module S E] [Module S E'] [Module S E'']
    [Module Rᵐᵒᵖ E] [Module Rᵐᵒᵖ E'] [Module Rᵐᵒᵖ E'']
    [SMulCommClass S Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E']
    [SMulCommClass S Rᵐᵒᵖ E'']
    [Module.Finite S E] [Module.Finite S E'] [Module.Finite S E'']
    [Module.Projective Rᵐᵒᵖ E] [Module.Projective Rᵐᵒᵖ E']
    [Module.Projective Rᵐᵒᵖ E'']

/-- **Every original bimodule map induces its actual derived coefficient map.**

For `f : E →ₗ[S] E'` satisfying right `R`-linearity, the native lift of
$T(f);Q_S$ is a natural map $D_E\to D_{E'}$. Its source and target come from
actual module projectivity, rather than an assumed homology comparison.

Source: derived here. -/
def projectiveBimoduleCoefficient (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e) :
    projectiveBimoduleDerived (R := R) (S := S) E ⟶
      projectiveBimoduleDerived (R := R) (S := S) E' :=
  Localization.liftNatTrans (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    (bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S)
    (bimoduleTensor (R := R) (S := S) E' ⋙ fgModuleDerivedQ S)
    (projectiveBimoduleDerived (S := S) E)
    (projectiveBimoduleDerived (S := S) E')
    (whiskerRight (bimoduleTensorTransformation f hf) (fgModuleDerivedQ S))

/-- **The quotient-object component is the original bounded coefficient map.**

For an original bounded finite-module complex `K`, the component of $D(f)$
at $Q_RK$ is $q_E(K)\,Q_S(T(f)_K)\,q_{E'}(K)^{-1}$, with the actual
native lifting components $q_E,q_{E'}$ and the same original complex.

Source: derived here. -/
theorem projectiveBimoduleCoefficient_app_Q (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    (K : CochainComplex.Bounded (FGModuleCat.{u} R)) :
    (projectiveBimoduleCoefficient f hf).app ((fgModuleDerivedQ R).obj K) =
      (Localization.Lifting.iso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
        (bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S)
        (projectiveBimoduleDerived (S := S) E)).hom.app K ≫
      (fgModuleDerivedQ S).map ((bimoduleTensorTransformation f hf).app K) ≫
      (Localization.Lifting.iso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
        (bimoduleTensor (R := R) (S := S) E' ⋙ fgModuleDerivedQ S)
        (projectiveBimoduleDerived (S := S) E')).inv.app K := by
  unfold projectiveBimoduleCoefficient
  exact Localization.liftNatTrans_app _ _ _ _ _ _ _ K

/-- **The original coefficient identity gives the derived identity.**

For a finite projective right coefficient `E`, native lifting preserves
$D(1_E)=1_{D_E}$. No scalar action on derived Hom sets is asserted.

Source: derived here. -/
@[simp] theorem projectiveBimoduleCoefficient_id :
    projectiveBimoduleCoefficient (R := R) (LinearMap.id : E →ₗ[S] E)
      (fun _ _ => rfl) = 𝟙 (projectiveBimoduleDerived (R := R) (S := S) E) := by
  unfold projectiveBimoduleCoefficient
  rw [boundedBimoduleCoefficient_id, whiskerRight_id', Localization.liftNatTrans_id]

/-- **Derived coefficient maps retain their original composition.**

For composable right-linear coefficient maps `f` and `g`, the actual maps
satisfy $D(g\circ f)=D(f);D(g)$ in the same bounded localization.

Source: derived here. -/
theorem projectiveBimoduleCoefficient_comp (f : E →ₗ[S] E') (g : E' →ₗ[S] E'')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    (hg : ∀ (r : R) (e : E'), g (op r • e) = op r • g e) :
    projectiveBimoduleCoefficient (g.comp f)
        (fun r e => (congrArg g (hf r e)).trans (hg r (f e))) =
      projectiveBimoduleCoefficient f hf ≫ projectiveBimoduleCoefficient g hg := by
  unfold projectiveBimoduleCoefficient
  rw [boundedBimoduleCoefficient_comp, whiskerRight_comp]
  exact (Localization.comp_liftNatTrans _ _ _ _ _ _ _ _ _ _).symm

/-- **The actual derived coefficient maps are natural in every localized source map.**

For `a : X ⟶ Y` in $D^b_{\mathrm{FG}}(R)$, the two routes to $D_{E'}Y$
through the original coefficient map `f` agree.

Source: derived here. -/
theorem projectiveBimoduleCoefficient_naturality (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    {X Y : FGModuleDerived R} (a : X ⟶ Y) :
    (projectiveBimoduleDerived (S := S) E).map a ≫
        (projectiveBimoduleCoefficient f hf).app Y =
      (projectiveBimoduleCoefficient f hf).app X ≫
        (projectiveBimoduleDerived (S := S) E').map a :=
  (projectiveBimoduleCoefficient f hf).naturality a

/-- **An actual coefficient equivalence gives an earned derived isomorphism.**

For an `S`-linear equivalence `e : E ≃ₗ[S] E'` preserving the right `R`-action,
native lifting of the original bounded coefficient isomorphism gives
$D_E\cong D_{E'}$. The input is a module equivalence, not a desired derived Iso.

Source: derived here. -/
def projectiveBimoduleCoefficientIso (e : E ≃ₗ[S] E')
    (he : ∀ (r : R) (x : E), e (op r • x) = op r • e x) :
    projectiveBimoduleDerived (R := R) (S := S) E ≅
      projectiveBimoduleDerived (R := R) (S := S) E' :=
  Localization.liftNatIso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    (bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S)
    (bimoduleTensor (R := R) (S := S) E' ⋙ fgModuleDerivedQ S)
    (projectiveBimoduleDerived (S := S) E)
    (projectiveBimoduleDerived (S := S) E')
    (isoWhiskerRight (bimoduleTensorCoefficientIso e he) (fgModuleDerivedQ S))

end CochainComplex.Bounded
