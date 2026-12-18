/-
Copyright \(c\) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.RetractCentralizerQuotient
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Source restriction and the quotient of actual hom groups

Let \(i:X\to Y\), \(r:Y\to X\) be an actual retract in preadditive \(C\).
Write \(p=i\circ r\), \(A=\operatorname{Cent}(p)\), and \(c:A\to\operatorname{End}(X)\)
for the published compression. The opposite ring \(A^{\mathrm{op}}\) acts by
precomposition on \(\operatorname{Hom}(Y,Z)\), and through \(c^{\mathrm{op}}\) on
\(\operatorname{Hom}(X,Z)\).

Restriction \(f\mapsto f\circ i\) and extension \(g\mapsto g\circ r\) are linear
for these actual actions. Their composite on the smaller hom group is identity.
On the larger hom group it is the original source projector \(f\mapsto f\circ p\).
Its complementary image is the restriction kernel, and the native quotient by
that kernel identifies with the smaller hom group.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {X Y : C} (r : Retract X Y) (Z : C)

local notation "A" => Subring.centralizer ({retractEndProjector r} : Set (End Y))

/-- **The larger hom group has the native opposite centralizer action.**
For \(A=\operatorname{Cent}(i\circ r)\), restrict the native
\(\operatorname{End}(Y)^{\mathrm{op}}\)-module on \(\operatorname{Hom}(Y,Z)\)
along the opposite of the actual centralizer inclusion.

Source: derived here.
-/
def retractLargerSourceHomModule : Module Aᵐᵒᵖ (Y ⟶ Z) :=
  Module.compHom _ (RingHom.op
    (Subring.centralizer ({retractEndProjector r} : Set (End Y))).subtype)

/-- **The smaller hom group uses the actual compressed opposite coefficients.**
The native \(\operatorname{End}(X)^{\mathrm{op}}\)-module on
\(\operatorname{Hom}(X,Z)\) restricts along \(c^{\mathrm{op}}\).
The coefficient ring need not be commutative.

Source: derived here.
-/
def retractSmallerSourceHomModule : Module Aᵐᵒᵖ (X ⟶ Z) :=
  Module.compHom _ (RingHom.op (retractCentralizerAction r))

/-- **Restriction to the original retract source is coefficient linear.**
For the two opposite centralizer modules, \(R(f)=f\circ i\) is linear.
Its scalar compatibility follows from the earned equation
\(a\circ i=i\circ c(a)\), rather than an assumed linear restriction map.

Source: derived here.
-/
def retractSourceRestrict :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    (Y ⟶ Z) →ₗ[Aᵐᵒᵖ] (X ⟶ Z) := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  refine { toFun := fun f => r.i ≫ f, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    rw [Preadditive.comp_add]
  · intro a f
    change r.i ≫ (a.unop.val.asHom ≫ f) =
      (retractCentralizerAction r a.unop).asHom ≫ (r.i ≫ f)
    rw [← Category.assoc, ← retractCentralizerAction_inclusion, Category.assoc]

/-- **Extension along the actual retraction is coefficient linear.**
For the same \(A^{\mathrm{op}}\)-modules, \(E(g)=g\circ r\) is linear.
The original equation \(r\circ a=c(a)\circ r\) supplies scalar compatibility.

Source: derived here.
-/
def retractSourceExtend :
    letI := retractSmallerSourceHomModule r Z
    letI := retractLargerSourceHomModule r Z
    (X ⟶ Z) →ₗ[Aᵐᵒᵖ] (Y ⟶ Z) := by
  letI := retractSmallerSourceHomModule r Z
  letI := retractLargerSourceHomModule r Z
  refine { toFun := fun f => r.r ≫ f, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    rw [Preadditive.comp_add]
  · intro a f
    change r.r ≫ ((retractCentralizerAction r a.unop).asHom ≫ f) =
      a.unop.val.asHom ≫ (r.r ≫ f)
    rw [← Category.assoc, ← retractCentralizerAction_retraction, Category.assoc]

/-- **The linear restriction reads the original inclusion.**
For an actual larger morphism \(f:Y\to Z\), the restricted morphism is
\(f\circ i:X\to Z\), with the original categorical maps unchanged.

Source: derived here.
-/
theorem retractSourceRestrict_apply (f : Y ⟶ Z) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    retractSourceRestrict r Z f = r.i ≫ f := rfl

/-- **The linear extension reads the original retraction.**
For \(f:X\to Z\), its extension is \(f\circ r:Y\to Z\).
This formula has no chosen comparison or inverse premise.

Source: derived here.
-/
theorem retractSourceExtend_apply (f : X ⟶ Z) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    retractSourceExtend r Z f = r.r ≫ f := rfl

/-- **Restriction after extension is the original smaller morphism.**
For the actual retract, \(R(E(f))=f\) follows from \(r\circ i=1_X\).
It holds as an equality of original arrows for every target \(Z\).

Source: derived here.
-/
theorem retractSourceRestrict_extend (f : X ⟶ Z) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    retractSourceRestrict r Z (retractSourceExtend r Z f) = f := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  change r.i ≫ (r.r ≫ f) = f
  rw [← Category.assoc, r.retract, Category.id_comp]

/-- **The original source extension is injective.**
For the two coefficient hom groups, equality \(E(f)=E(g)\) implies \(f=g\)
by applying the actual restriction, which is its left inverse.

Source: derived here.
-/
theorem retractSourceExtend_injective :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    Function.Injective (retractSourceExtend r Z) := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  intro f g h
  have h' := congrArg (retractSourceRestrict r Z) h
  rw [retractSourceRestrict_extend, retractSourceRestrict_extend] at h'
  exact h'

/-- **Restriction is surjective with the original extension as preimage.**
Every \(f:X\to Z\) is the restriction of \(f\circ r\), independently of
the target object and without a categorical epimorphism premise on \(i\).

Source: derived here.
-/
theorem retractSourceRestrict_surjective :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    Function.Surjective (retractSourceRestrict r Z) := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  intro f
  exact ⟨retractSourceExtend r Z f, retractSourceRestrict_extend r Z f⟩

/-- **The coefficient-linear hom projector is original precomposition by \(p\).**
For \(p=i\circ r\), define \(P=E\circ R\) on \(\operatorname{Hom}(Y,Z)\).
Its defining maps are the original restriction and extension.

Source: derived here.
-/
def retractSourceHomProjector :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    (Y ⟶ Z) →ₗ[Aᵐᵒᵖ] (Y ⟶ Z) := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  exact (retractSourceExtend r Z).comp (retractSourceRestrict r Z)

/-- **The hom projector has its actual source-endomorphism reader.**
For \(f:Y\to Z\), the coefficient-linear operator satisfies \(P(f)=f\circ p\).
Native diagrammatic composition is retained in the statement.

Source: derived here.
-/
theorem retractSourceHomProjector_apply (f : Y ⟶ Z) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    retractSourceHomProjector r Z f = (retractEndProjector r).asHom ≫ f := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  change r.r ≫ (r.i ≫ f) = (r.r ≫ r.i) ≫ f
  exact (Category.assoc _ _ _).symm

/-- **The actual source hom projector is idempotent.**
For \(P=E\circ R\), the original identity \(R\circ E=1\) gives \(P^2=P\)
on the coefficient hom group. No idempotent splitting is assumed in \(C\).

Source: derived here.
-/
theorem retractSourceHomProjector_idempotent :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    (retractSourceHomProjector r Z).comp (retractSourceHomProjector r Z) =
      retractSourceHomProjector r Z := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  apply LinearMap.ext
  intro f
  change retractSourceExtend r Z
      (retractSourceRestrict r Z (retractSourceExtend r Z (retractSourceRestrict r Z f))) =
    retractSourceExtend r Z (retractSourceRestrict r Z f)
  rw [retractSourceRestrict_extend]

/-- **The restriction kernel is the complementary projector image.**
For the original opposite centralizer module on \(\operatorname{Hom}(Y,Z)\),
\(\ker R=\operatorname{im}(1-P)\), as actual native submodules.

Source: derived here.
-/
theorem retractSourceRestrict_ker_eq_complement_range :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    (retractSourceRestrict r Z).ker = (LinearMap.id - retractSourceHomProjector r Z).range := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  ext f
  constructor
  · intro hf
    refine ⟨f, ?_⟩
    change f - retractSourceExtend r Z (retractSourceRestrict r Z f) = f
    rw [LinearMap.mem_ker.mp hf, map_zero, sub_zero]
  · rintro ⟨f, rfl⟩
    change retractSourceRestrict r Z
      (f - retractSourceExtend r Z (retractSourceRestrict r Z f)) = 0
    rw [map_sub, retractSourceRestrict_extend, sub_self]

/-- **The quotient of the larger hom group is the original smaller hom group.**
For the actual restriction \(R\), the native quotient by \(\ker R\) is
linearly equivalent to \(\operatorname{Hom}(X,Z)\) over \(A^{\mathrm{op}}\).
Surjectivity is earned from the original extension.

Source: derived here.
-/
def retractSourceHomQuotientEquiv :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    ((Y ⟶ Z) ⧸ (retractSourceRestrict r Z).ker) ≃ₗ[Aᵐᵒᵖ] (X ⟶ Z) := by
  letI := retractLargerSourceHomModule r Z
  letI := retractSmallerSourceHomModule r Z
  exact (retractSourceRestrict r Z).quotKerEquivOfSurjective
    (retractSourceRestrict_surjective r Z)

/-- **The quotient reader is literal restriction to the original source.**
For \(f:Y\to Z\), its quotient class maps to \(f\circ i\), with the actual
source retract and opposite centralizer coefficients retained.

Source: derived here.
-/
theorem retractSourceHomQuotientEquiv_mk (f : Y ⟶ Z) :
    letI := retractLargerSourceHomModule r Z
    letI := retractSmallerSourceHomModule r Z
    retractSourceHomQuotientEquiv r Z (Submodule.Quotient.mk f) = r.i ≫ f := rfl

end CategoryTheory.Limits.WeightedKernel
