/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedDualModels
public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedComparison

/-!
# **Opposite naturality of selected injective model comparisons**

Let $C$ be abelian and $P_X,Q_X,R_X$ chosen injective resolutions. Their
identity-base comparison $b_{P,Q,X}:P_X\to Q_X$ opposes to a map from the
projective dual of $Q_X$ to the projective dual of $P_X$. The resulting
comparison is natural for the original opposite source maps and reverses
the order of family composition. Its canonical projective chart retains
the same original degree-zero augmentation.

Write $\mathcal D_P$ for the dual selected model functor and
$\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\to\mathcal D_P$ for this comparison.
The homotopy-class notation $[u]$ retains the actual original cochain map.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P Q R : ∀ X : C, InjectiveResolution X)

/-- **Opposite family equivalence.**
Let $C$ be abelian and $P,Q,R$ actual injective resolution families. Write $\mathcal D_P$ for
the dual model functor and $\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\cong\mathcal D_P$ for the
opposite identity-base comparison.

 For $X\in C^{\mathrm{op}}$, the opposite
injective comparison gives a cochain homotopy equivalence $Q_X^{\mathrm{op}}\simeq
P_X^{\mathrm{op}}$.

Source: derived here. -/
def comparisonEquiv (X : Cᵒᵖ) :
    HomotopyEquiv (resolution Q X).complex (resolution P X).complex where
  hom := (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
    (InjectiveResolution.homotopyEquiv (P X.unop) (Q X.unop)).hom.op
  inv := (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
    (InjectiveResolution.homotopyEquiv (P X.unop) (Q X.unop)).inv.op
  homotopyHomInvId := by
    have h := (InjectiveResolution.homotopyEquiv (P X.unop)
      (Q X.unop)).homotopyInvHomId.op
    simpa only [op_comp, op_id, Functor.map_comp, Functor.map_id] using! h
  homotopyInvHomId := by
    have h := (InjectiveResolution.homotopyEquiv (P X.unop)
      (Q X.unop)).homotopyHomInvId.op
    simpa only [op_comp, op_id, Functor.map_comp, Functor.map_id] using! h

/-- **Opposite comparison component.**
Let $C$ be abelian and $P,Q,R$ actual injective resolution families. Write $\mathcal D_P$ for
the dual model functor and $\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\cong\mathcal D_P$ for the
opposite identity-base comparison.

 The actual map $[b_{P,Q,X}^{\mathrm{op}}]$
compares $\mathcal D_Q(X)$ with $\mathcal D_P(X)$.

Source: derived here. -/
def comparisonComponent (X : Cᵒᵖ) : (models Q).obj X ≅ (models P).obj X :=
  HomotopyCategory.isoOfHomotopyEquiv (comparisonEquiv P Q X)

/-- **Original opposite map reader.**
Let $C$ be abelian and $P,Q,R$ actual injective resolution families. Write $\mathcal D_P$ for
the dual model functor and $\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\cong\mathcal D_P$ for the
opposite identity-base comparison.

 The component is the opposite of the
original identity-base descent from $P_X$ to $Q_X$.

Source: derived here. -/
@[simp]
theorem comparisonComponent_hom (X : Cᵒᵖ) :
    (comparisonComponent P Q X).hom =
      (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map
        ((HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc (𝟙 X.unop) (Q X.unop) (P X.unop)).op) := rfl

/-- **Opposite original source square.**
Let $C$ be abelian and $P,Q,R$ actual injective resolution families. Write $\mathcal D_P$ for
the dual model functor and $\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\cong\mathcal D_P$ for the
opposite identity-base comparison.

 For $f:X\to Y$ in $C^{\mathrm{op}}$,
$\theta_Y^{\mathrm{op}}\mathcal D_Q(f)=\mathcal D_P(f)\theta_X^{\mathrm{op}}$.

Source: derived here. -/
@[reassoc]
theorem comparisonComponent_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (models Q).map f ≫ (comparisonComponent P Q Y).hom =
      (comparisonComponent P Q X).hom ≫ (models P).map f := by
  rw [models_map, comparisonComponent_hom, comparisonComponent_hom, models_map,
    ← (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map_comp,
    ← (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map_comp]
  apply HomotopyCategory.eq_of_homotopy
  have h := (Selected.comparisonCochainHomotopy P Q f.unop).op.symm
  simpa only [cochainMap, op_comp, Functor.map_comp] using! h

/-- **Whole opposite family comparison.**
Let $C$ be abelian and $P,Q,R$ actual injective resolution families. Write $\mathcal D_P$ for
the dual model functor and $\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\cong\mathcal D_P$ for the
opposite identity-base comparison.

 The original augmented comparisons give
$\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\cong\mathcal D_P$.

Source: derived here. -/
def comparison : models Q ≅ models P :=
  NatIso.ofComponents (comparisonComponent P Q) (by
    intro X Y f
    exact comparisonComponent_naturality P Q f)

/-- **Opposite identity comparison.**
Let $C$ be abelian and $P,Q,R$ actual injective resolution families. Write $\mathcal D_P$ for
the dual model functor and $\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\cong\mathcal D_P$ for the
opposite identity-base comparison.

 The actual comparison of a family with itself
is the identity of $\mathcal D_P$.

Source: derived here. -/
@[simp]
theorem comparison_self : comparison P P = Iso.refl (models P) := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  change (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map
      ((HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X.unop) (P X.unop) (P X.unop)).op) = 𝟙 _
  rw [← (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map_id]
  apply HomotopyCategory.eq_of_homotopy
  have h := (InjectiveResolution.descIdHomotopy X.unop (P X.unop)).op
  simpa only [op_id, Functor.map_id] using! h

/-- **Reversed family composition.**
Let $C$ be abelian and $P,Q,R$ actual injective resolution families. Write $\mathcal D_P$ for
the dual model functor and $\theta^{\mathrm{op}}_{P,Q}:\mathcal D_Q\cong\mathcal D_P$ for the
opposite identity-base comparison.

 Opposing the original family comparisons gives
$\theta^{\mathrm{op}}_{P,Q}\theta^{\mathrm{op}}_{Q,R}=\theta^{\mathrm{op}}_{P,R}$.

Source: derived here. -/
theorem comparison_trans : comparison Q R ≪≫ comparison P Q = comparison P R := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  change (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map
      ((HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X.unop) (R X.unop) (Q X.unop)).op) ≫
      (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map
        ((HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc (𝟙 X.unop) (Q X.unop) (P X.unop)).op) =
    (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map
      ((HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X.unop) (R X.unop) (P X.unop)).op)
  rw [← (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map_comp]
  apply HomotopyCategory.eq_of_homotopy
  have h := (InjectiveResolution.descCompHomotopy (𝟙 X.unop) (𝟙 X.unop)
    (P X.unop) (Q X.unop) (R X.unop)).op.symm
  simpa only [Category.id_comp, op_comp, Functor.map_comp] using! h

end CategoryTheory.InjectiveResolution.Selected.Dual
