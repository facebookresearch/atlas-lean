/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Linear.Basic
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitRightDerivedCoordinates

/-!
# Compatible scalar coefficient actions on split Roos and R1 coordinates

In an arbitrary linear abelian category, scalar identities form actual natural
endomorphisms of every inverse system. They are compatible with all original
short-complex maps. Their countable product and Roos cokernel maps are scalar
identities, by the native projection equations.

The actual natural R1 object chart then proves the same statement for the
first-derived inverse-limit map. No linearity theorem for an unspecified derived
model is assumed. The resulting action on every original split-sequence coordinate
is scalar multiplication, with all category and module universes independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR uC vC

namespace CategoryTheory.Limits

variable {R : Type uR} [Semiring R]
  {C : Type uC} [Category.{vC} C] [Abelian C] [Linear R C]
  [HasCountableProducts C]

/-- **Scalar coefficients are actual natural tower endomorphisms.** For
\(c\in R\) and original inverse system \(A\), the component at every object
is \(c1_{A_n}\). Native category linearity supplies naturality of the original
bonding maps. The ring and category universes are independent.

Source: derived here. -/
def sequentialScalarCoefficient (c : R) (A : ℕᵒᵖ ⥤ C) : A ⟶ A where
  app n := c • 𝟙 (A.obj n)
  naturality f := by
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- **Scalar product maps are the actual scalar identity.** The countable
product map of \(c1_A\) is \(c1_{\prod A_n}\). This follows from the native
component product projections, in the displayed linear and product contexts.

Source: derived here. -/
theorem sequentialProductMap_scalarCoefficient (c : R) (A : ℕᵒᵖ ⥤ C) :
    sequentialProductMap (sequentialScalarCoefficient c A) = c • 𝟙 (sequentialProduct A) := by
  apply Pi.hom_ext
  intro n
  rw [sequentialProductMap_π, Linear.smul_comp, Category.id_comp]
  change Pi.π (fun n : ℕ => A.obj (op n)) n ≫ (c • 𝟙 (A.obj (op n))) = _
  rw [Linear.comp_smul, Category.comp_id]

/-- **Scalar Roos cokernel maps are the actual scalar identity.** For the same
original \(A\), its first Roos map of \(c1_A\) is \(c1_{\lim^1_{\mathrm{Roos}}A}\).
The native cokernel projection is epic and retains the original scalar product map.
All displayed linear and countable-product contexts are retained.

Source: derived here. -/
theorem sequentialLimOneMap_scalarCoefficient (c : R) (A : ℕᵒᵖ ⥤ C) :
    sequentialLimOneMap (sequentialScalarCoefficient c A) = c • 𝟙 (sequentialLimOne A) := by
  apply (cancel_epi (sequentialLimOneπ A)).mp
  rw [sequentialLimOneπ_comp_map, sequentialProductMap_scalarCoefficient,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- **Scalar coefficients form an actual compatible original sequence map.**
For any short complex of inverse systems \(S\), use \(c1\) on all three systems.
The two squares commute by native category linearity at every object.
No splitting or limit-exactness premise is required for this construction.

Source: derived here. -/
def sequentialScalarSequenceCoefficient (c : R) (S : ShortComplex (ℕᵒᵖ ⥤ C)) : S ⟶ S where
  τ₁ := sequentialScalarCoefficient c S.X₁
  τ₂ := sequentialScalarCoefficient c S.X₂
  τ₃ := sequentialScalarCoefficient c S.X₃
  comm₁₂ := by
    apply NatTrans.ext
    intro n
    change (c • 𝟙 _) ≫ S.f.app n = S.f.app n ≫ (c • 𝟙 _)
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  comm₂₃ := by
    apply NatTrans.ext
    intro n
    change (c • 𝟙 _) ≫ S.g.app n = S.g.app n ≫ (c • 𝟙 _)
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

variable [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **The original positive split coordinate has the actual compatible scalar action.**
For original objectwise split \(S\), coherent \(x:U\to\lim S.X_3\), and \(c\in R\),
the original first Roos scalar map acts by \(c\) on its coordinate.
This is an actual compatible coefficient action, with all displayed contexts retained.

Source: derived here. -/
theorem sequentialSplitBoundaryCoordinate_scalar_action (c : R)
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitBoundaryCoordinate S h U x ≫
        sequentialLimOneMap (sequentialScalarCoefficient c S.X₁) =
      c • sequentialSplitBoundaryCoordinate S h U x := by
  rw [sequentialLimOneMap_scalarCoefficient, Linear.comp_smul, Category.comp_id]

/-- **The scalar coordinate agrees with its original limit-system coefficient map.**
For the actual scalar short-complex map of \(S\), the coordinate of its limit
image is \(c\) times the original positive Roos coordinate. The statement uses
source naturality and retains the original splitting data and all displayed contexts.

Source: derived here. -/
theorem sequentialSplitBoundaryCoordinate_scalar_input (c : R)
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitBoundaryCoordinate S h U
        (x ≫ limMap (sequentialScalarCoefficient c S.X₃)) =
      c • sequentialSplitBoundaryCoordinate S h U x := by
  rw [← sequentialSplitBoundaryCoordinate_naturality
    (sequentialScalarSequenceCoefficient c S) h h U x]
  exact sequentialSplitBoundaryCoordinate_scalar_action c S h U x

variable [HasExactLimitsOfShape (Discrete ℕᵒᵖ) C] [EnoughInjectives C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

/-- **Actual first-derived scalar maps are read from the published object chart.**
For any original inverse system \(A\), \(R^1\lim(c1_A)=c1_{R^1\lim A}\).
The proof uses the original scalar Roos map and the native object-isomorphism
formula, not an expected derived-linearity premise. All displayed contexts are retained.

Source: derived here. -/
theorem sequentialRightDerivedOneMap_scalarCoefficient (c : R) (A : ℕᵒᵖ ⥤ C) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map
        (sequentialScalarCoefficient c A) =
      c • 𝟙 (((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj A) := by
  rw [sequentialRightDerivedOne_map_eq, sequentialLimOneMap_scalarCoefficient,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]

/-- **The actual R1 split coordinate has the compatible scalar coefficient action.**
For coherent \(x\), original objectwise split \(S\), and \(c\in R\), its actual
first-derived original scalar map acts by \(c\) on the constructed coordinate.
This uses the published R1 object chart, without identifying a native R1 connecting map.
All displayed linear, exact-product and resolution contexts are retained.

Source: derived here. -/
theorem sequentialSplitRightDerivedCoordinate_scalar_action (c : R)
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h U x ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map
          (sequentialScalarCoefficient c S.X₁) =
      c • sequentialSplitRightDerivedCoordinate S h U x := by
  rw [sequentialRightDerivedOneMap_scalarCoefficient, Linear.comp_smul, Category.comp_id]

/-- **The actual R1 scalar action respects the original limit coefficient input.**
The actual scalar sequence map sends the coherent quotient input to its limit
coefficient image, whose R1 coordinate is \(c\) times the original coordinate.
This follows from source naturality and the actual scalar object-chart law,
with all displayed native contexts retained.

Source: derived here. -/
theorem sequentialSplitRightDerivedCoordinate_scalar_input (c : R)
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h U
        (x ≫ limMap (sequentialScalarCoefficient c S.X₃)) =
      c • sequentialSplitRightDerivedCoordinate S h U x := by
  rw [← sequentialSplitRightDerivedCoordinate_naturality
    (sequentialScalarSequenceCoefficient c S) h h U x]
  exact sequentialSplitRightDerivedCoordinate_scalar_action c S h U x

end CategoryTheory.Limits
