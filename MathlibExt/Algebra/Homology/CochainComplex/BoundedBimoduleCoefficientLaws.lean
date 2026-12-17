/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.BoundedBimoduleTensor

/-!
# Actual coefficient-map laws on bounded finite-module tensor complexes

The coefficient maps are the existing maps of the original bimodule factors.
Native bounded prolongation retains their identity, composition, naturality
and original degreewise component values, without flatness assumptions.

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

/-- **The coefficient identity is the bounded tensor identity.**

On the original finite coefficient `E`, the map $1_E$ induces
$T(1_E)=1_{T_E}$ on every bounded finite-module complex.

Source: derived here. -/
@[simp] theorem boundedBimoduleCoefficient_id :
    bimoduleTensorTransformation (R := R) (LinearMap.id : E →ₗ[S] E)
        (fun _ _ => rfl) = 𝟙 (bimoduleTensor (R := R) (S := S) E) := by
  unfold bimoduleTensorTransformation
  rw [FGModuleCat.bimoduleTensorTransformation_id,
    NatTrans.mapCochainComplexBounded_id]

/-- **Original coefficient maps compose in their original order.**

For `f : E →ₗ[S] E'` and `g : E' →ₗ[S] E''` commuting with the right
`R`-actions, the map $g\circ f$ induces $T(f);T(g)$.

Source: derived here. -/
theorem boundedBimoduleCoefficient_comp (f : E →ₗ[S] E') (g : E' →ₗ[S] E'')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    (hg : ∀ (r : R) (e : E'), g (op r • e) = op r • g e) :
    bimoduleTensorTransformation (g.comp f)
        (fun r e => (congrArg g (hf r e)).trans (hg r (f e))) =
      bimoduleTensorTransformation f hf ≫ bimoduleTensorTransformation g hg := by
  unfold bimoduleTensorTransformation
  rw [FGModuleCat.bimoduleTensorTransformation_comp,
    NatTrans.mapCochainComplexBounded_comp]

/-- **The bounded coefficient transformation retains the original map in every degree.**

For an original bounded complex `K`, degree `j` has the actual finite-module
coefficient component supplied by the existing tensor functor.

Source: derived here. -/
theorem boundedBimoduleCoefficient_degree (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    (K : CochainComplex.Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    ((bimoduleTensorTransformation f hf).app K).hom.f j =
      FGModuleCat.bimoduleTensorCoefficientComponent f hf (K.obj.X j) :=
  bimoduleTensorTransformation_app_f f hf K j

/-- **Coefficient maps commute with original bounded complex maps.**

For `a : K ⟶ L`, the routes $T_E(K)\to T_{E'}(L)$ formed from `a` and
the supplied coefficient map `f` are equal.

Source: derived here. -/
theorem boundedBimoduleCoefficient_naturality (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (a : K ⟶ L) :
    (bimoduleTensor (R := R) (S := S) E).map a ≫
        (bimoduleTensorTransformation f hf).app L =
      (bimoduleTensorTransformation f hf).app K ≫
        (bimoduleTensor (R := R) (S := S) E').map a :=
  (bimoduleTensorTransformation f hf).naturality a

end CochainComplex.Bounded
