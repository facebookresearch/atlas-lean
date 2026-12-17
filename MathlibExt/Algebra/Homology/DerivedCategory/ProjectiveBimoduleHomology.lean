/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.FGModuleDerivedHomology

/-!
# Actual homology of projective-coefficient tensor on bounded localizations

The existing projective coefficient maps act on native localized homology.
Original bounded tensor homology is related by actual lifting isomorphisms;
no raw tensor vector is identified with a homology class by an assumption.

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

/-- **The actual homology functor of projective-coefficient derived tensor.**

For coefficient `E` and degree `j`, the functor on the original localization
is $H^j_S\circ D_E$. Both factors are the constructed native lifts.

Source: derived here. -/
abbrev projectiveBimoduleHomology (E : Type u) [AddCommGroup E] [Module S E]
    [Module Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E]
    [Module.Projective Rᵐᵒᵖ E] (j : ℤ) : FGModuleDerived R ⥤ ModuleCat.{u} S :=
  projectiveBimoduleDerived (R := R) (S := S) E ⋙ fgDerivedHomology S j

/-- **The original derived coefficient map acts on native homology.**

For right-linear `f : E →ₗ[S] E'`, the induced transformation is the native
functor image of $D(f)$ under actual degree-`j` homology.

Source: derived here. -/
def projectiveBimoduleHomologyCoefficient (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e) (j : ℤ) :
    projectiveBimoduleHomology (R := R) (S := S) E j ⟶
      projectiveBimoduleHomology (R := R) (S := S) E' j :=
  whiskerRight (projectiveBimoduleCoefficient f hf) (fgDerivedHomology S j)

/-- **Native homology keeps the derived coefficient identity.**

For the original finite projective right coefficient `E`, the map induced
by $1_E$ is the identity of $H^j_S\circ D_E$.

Source: derived here. -/
@[simp] theorem projectiveBimoduleHomologyCoefficient_id (j : ℤ) :
    projectiveBimoduleHomologyCoefficient (R := R) (LinearMap.id : E →ₗ[S] E)
        (fun _ _ => rfl) j = 𝟙 (projectiveBimoduleHomology (R := R) (S := S) E j) := by
  unfold projectiveBimoduleHomologyCoefficient
  rw [projectiveBimoduleCoefficient_id, whiskerRight_id']

/-- **Native homology keeps the original coefficient composition.**

For composable right-linear `f` and `g`, the two native homology maps compose
as $H^j(D(g\circ f))=H^j(D(f));H^j(D(g))$.

Source: derived here. -/
theorem projectiveBimoduleHomologyCoefficient_comp (f : E →ₗ[S] E') (g : E' →ₗ[S] E'')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    (hg : ∀ (r : R) (e : E'), g (op r • e) = op r • g e) (j : ℤ) :
    projectiveBimoduleHomologyCoefficient (g.comp f)
        (fun r e => (congrArg g (hf r e)).trans (hg r (f e))) j =
      projectiveBimoduleHomologyCoefficient f hf j ≫
        projectiveBimoduleHomologyCoefficient g hg j := by
  unfold projectiveBimoduleHomologyCoefficient
  rw [projectiveBimoduleCoefficient_comp, whiskerRight_comp]

/-- **The actual homology coefficient map commutes with every localized map.**

For `a : X ⟶ Y` in the original bounded-FG localization, the routes from
$H^j(D_EX)$ to $H^j(D_{E'}Y)$ agree for the actual coefficient map `f`.

Source: derived here. -/
theorem projectiveBimoduleHomologyCoefficient_naturality (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e) (j : ℤ)
    {X Y : FGModuleDerived R} (a : X ⟶ Y) :
    (projectiveBimoduleHomology (R := R) (S := S) E j).map a ≫
        (projectiveBimoduleHomologyCoefficient f hf j).app Y =
      (projectiveBimoduleHomologyCoefficient f hf j).app X ≫
        (projectiveBimoduleHomology (R := R) (S := S) E' j).map a :=
  (projectiveBimoduleHomologyCoefficient f hf j).naturality a

/-- **Native homology of derived tensor has its original bounded source Iso.**

For every `j`, the actual source comparison is
$Q_R;(D_E;H^j_S)\cong T_E;H^j_{S,\mathrm{bounded}}$. It is built from
native associators and the two earned lifting factorizations.

Source: derived here. -/
def projectiveBimoduleHomologySourceIso (E : Type u) [AddCommGroup E] [Module S E]
    [Module Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E]
    [Module.Projective Rᵐᵒᵖ E] (j : ℤ) :
    fgModuleDerivedQ R ⋙ projectiveBimoduleHomology (R := R) (S := S) E j ≅
      bimoduleTensor (R := R) (S := S) E ⋙ fgBoundedHomology S j :=
  (Functor.associator (fgModuleDerivedQ R) (projectiveBimoduleDerived (S := S) E)
      (fgDerivedHomology S j)).symm ≪≫
    isoWhiskerRight (projectiveBimoduleDerivedFactors E) (fgDerivedHomology S j) ≪≫
    Functor.associator (bimoduleTensor (S := S) E) (fgModuleDerivedQ S)
      (fgDerivedHomology S j) ≪≫
    isoWhiskerLeft (bimoduleTensor (S := S) E) (fgDerivedHomologyFactors S j)

/-- **The bounded-source homology comparison is natural in original complex maps.**

For `a : K ⟶ L`, the native derived-homology map and original bounded
homology map agree under the source comparison of `projectiveBimoduleHomologySourceIso`.

Source: derived here. -/
theorem projectiveBimoduleHomologySourceIso_naturality (E : Type u)
    [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E]
    [Module.Finite S E] [Module.Projective Rᵐᵒᵖ E] (j : ℤ)
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (a : K ⟶ L) :
    (projectiveBimoduleHomology (R := R) (S := S) E j).map ((fgModuleDerivedQ R).map a) ≫
        (projectiveBimoduleHomologySourceIso E j).hom.app L =
      (projectiveBimoduleHomologySourceIso E j).hom.app K ≫
        (fgBoundedHomology S j).map ((bimoduleTensor (S := S) E).map a) :=
  (projectiveBimoduleHomologySourceIso E j).hom.naturality a

end CochainComplex.Bounded
