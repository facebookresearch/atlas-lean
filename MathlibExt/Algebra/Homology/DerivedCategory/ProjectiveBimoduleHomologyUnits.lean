/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleHomology
public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleRegular
public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleIntegerCoefficient

/-!
# Native homology units and integer coefficient coherence

The actual homology functors preserve the regular tensor unit and the
constructed integer coefficient transformations. Their order and minus-one
inverse come from original module maps, not a scalar action on derived Hom sets.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace CochainComplex.Bounded

variable (R : Type u) [Ring R]

/-- **Regular derived tensor preserves the original native homology functor.**

For degree `j`, the actual regular derived unit gives
$D_R;H^j_R\cong H^j_R$ on the original bounded-FG localization.

Source: derived here. -/
def projectiveBimoduleRegularHomologyIso (j : ℤ) :
    projectiveBimoduleDerived (R := R) (S := R) R ⋙ fgDerivedHomology R j ≅
      fgDerivedHomology R j :=
  isoWhiskerRight (projectiveBimoduleRegularIso R) (fgDerivedHomology R j) ≪≫
    Functor.leftUnitor (fgDerivedHomology R j)

/-- **The regular native homology unit is natural on original localized maps.**

For `a : X ⟶ Y`, the two routes from $H^j(D_RX)$ to $H^j(Y)$ agree
under the earned regular homology comparison.

Source: derived here. -/
theorem projectiveBimoduleRegularHomologyIso_naturality (j : ℤ)
    {X Y : FGModuleDerived R} (a : X ⟶ Y) :
    (fgDerivedHomology R j).map
        ((projectiveBimoduleDerived (R := R) (S := R) R).map a) ≫
        (projectiveBimoduleRegularHomologyIso R j).hom.app Y =
      (projectiveBimoduleRegularHomologyIso R j).hom.app X ≫
        (fgDerivedHomology R j).map a :=
  (projectiveBimoduleRegularHomologyIso R j).hom.naturality a

variable {R S : Type u} [Ring R] [Ring S]
    (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
    [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E] [Module.Projective Rᵐᵒᵖ E]

/-- **Original integer coefficients act on the actual native tensor homology.**

For `z : ℤ` and degree `j`, apply native $H^j_S$ to the constructed
derived coefficient transformation $D(m_z)$ of the same original coefficient.

Source: derived here. -/
def projectiveBimoduleIntegerHomology (z : ℤ) (j : ℤ) :
    projectiveBimoduleHomology (R := R) (S := S) E j ⟶
      projectiveBimoduleHomology (R := R) (S := S) E j :=
  whiskerRight (projectiveBimoduleIntegerCoefficient (R := R) (S := S) E z)
    (fgDerivedHomology S j)

/-- **Native tensor homology keeps the integer unit coefficient.**

The original coefficient $m_1$ acts as the identity of $D_E;H^j_S$.

Source: derived here. -/
@[simp] theorem projectiveBimoduleIntegerHomology_one (j : ℤ) :
    projectiveBimoduleIntegerHomology (R := R) (S := S) E 1 j =
      𝟙 (projectiveBimoduleHomology (R := R) (S := S) E j) := by
  unfold projectiveBimoduleIntegerHomology
  rw [projectiveBimoduleIntegerCoefficient_one, whiskerRight_id']

/-- **Native tensor homology keeps the ordered integer coefficient composition.**

The map for `n` followed by the map for `m` is the map for $mn$ on the
actual degree-`j` native homology functor.

Source: derived here. -/
theorem projectiveBimoduleIntegerHomology_comp (m n : ℤ) (j : ℤ) :
    projectiveBimoduleIntegerHomology (R := R) (S := S) E n j ≫
        projectiveBimoduleIntegerHomology (R := R) (S := S) E m j =
      projectiveBimoduleIntegerHomology (R := R) (S := S) E (m * n) j := by
  unfold projectiveBimoduleIntegerHomology
  rw [← whiskerRight_comp, projectiveBimoduleIntegerCoefficient_comp]

/-- **The actual native homology negation is an earned involutive Iso.**

Apply the native homology functor to the original derived minus-one
coefficient Iso; both directions retain that same coefficient transformation.

Source: derived here. -/
def projectiveBimoduleHomologyNegationIso (j : ℤ) :
    projectiveBimoduleHomology (R := R) (S := S) E j ≅
      projectiveBimoduleHomology (R := R) (S := S) E j :=
  isoWhiskerRight (projectiveBimoduleNegationIso (R := R) (S := S) E)
    (fgDerivedHomology S j)

/-- **The integer native homology coefficient is natural on every localized map.**

For `a : X ⟶ Y`, the original integer coefficient map commutes with
$H^j(D_Ea)$ in the same actual bounded-FG localization.

Source: derived here. -/
theorem projectiveBimoduleIntegerHomology_naturality (z : ℤ) (j : ℤ)
    {X Y : FGModuleDerived R} (a : X ⟶ Y) :
    (projectiveBimoduleHomology (R := R) (S := S) E j).map a ≫
        (projectiveBimoduleIntegerHomology E z j).app Y =
      (projectiveBimoduleIntegerHomology E z j).app X ≫
        (projectiveBimoduleHomology (R := R) (S := S) E j).map a :=
  (projectiveBimoduleIntegerHomology E z j).naturality a

end CochainComplex.Bounded
