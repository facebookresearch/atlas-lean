/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassQuotientComparison
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Tactic

/-!
# Nonfaithful matrix coefficients and a genuinely nonflat tensor witness

Work in native \(\mathbb Z\)-modules. Entrywise reduction sends
\(R=M_2(\mathbb Z)\) onto \(S=M_2(\mathbb Z/4)\), and sends their two-coordinate
source retracts to an actual retract of arrows. Opposite diagonal coefficient
rings retain the original noncommutative multiplication.

The coefficient map kills \(4I\), but the native source quotient comparison is
injective because the actual smaller source reduction is epic. A nonzero
matrix quotient class remains nonzero after comparison.

The same scalar change has a genuine tensor obstruction: multiplication by
four is injective on \(\mathbb Z\), while its native tensor map with
\(\mathbb Z/4\) kills the nonzero tensor \(1\otimes1\). No exactness or
flatness of scalar extension is assumed in the source comparison.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel
open scoped TensorProduct

namespace NonflatSourceRetractCoefficients

universe u

/-- **The original source retract is the first-coordinate integer-module retract.**
For any ring \(R\), use \(x\mapsto(x,0)\) and \((x,y)\mapsto x\) on its
native underlying \(\mathbb Z\)-modules.

Source: derived here.
-/
def pairRetract (R : Type u) [Ring R] :
    Retract (ModuleCat.of ℤ R) (ModuleCat.of ℤ (R × R)) where
  i := ModuleCat.ofHom (LinearMap.inl ℤ R R)
  r := ModuleCat.ofHom (LinearMap.fst ℤ R R)
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **Right multiplication is linear on the actual underlying integer module.**
For arbitrary \(R\), reinterpret the additive map \(x\mapsto xa\) through
the native additive-hom-to-integer-linear-map construction.

Source: derived here.
-/
def rightZ {R : Type u} [Ring R] (a : R) : R →ₗ[ℤ] R :=
  (AddMonoidHom.mk' (fun x => x * a) (fun x y => add_mul x y a)).toIntLinearMap

/-- **The diagonal acts by actual ordered right multiplication on two coordinates.**
For \(a,b\in R\), use \((x,y)\mapsto(xa,yb)\) on the original integer module.

Source: derived here.
-/
def diagonalZ {R : Type u} [Ring R] (a b : R) : R × R →ₗ[ℤ] R × R :=
  ((rightZ a).comp (LinearMap.fst ℤ R R)).prod
    ((rightZ b).comp (LinearMap.snd ℤ R R))

/-- **The actual diagonal endomorphism uses the opposite coefficient pair.**
For \((a,b)\in R^{\mathrm{op}}\times R^{\mathrm{op}}\), right multiplication
gives an endomorphism of the original larger integer-module source.

Source: derived here.
-/
def diagonalEnd {R : Type u} [Ring R] (a : Rᵐᵒᵖ × Rᵐᵒᵖ) :
    End (ModuleCat.of ℤ (R × R)) :=
  End.of (ModuleCat.ofHom (diagonalZ a.1.unop a.2.unop))

/-- **Each actual diagonal coefficient commutes with the original projector.**
For \(R\), the first-coordinate projector and diagonal right multiplication
commute on the original module. This earns the centralizer membership.

Source: derived here.
-/
theorem diagonalEnd_mem_centralizer {R : Type u} [Ring R] (a : Rᵐᵒᵖ × Rᵐᵒᵖ) :
    diagonalEnd a ∈
      Subring.centralizer ({retractEndProjector (pairRetract R)} :
        Set (End (ModuleCat.of ℤ (R × R)))) := by
  apply Subring.mem_centralizer_iff.mpr
  intro p hp
  have hp' : p = retractEndProjector (pairRetract R) := Set.mem_singleton_iff.mp hp
  subst p
  apply End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.1 * a.1.unop, 0) = (x.1 * a.1.unop, 0 * a.2.unop)
  apply Prod.ext
  · rfl
  · exact (zero_mul _).symm

/-- **The original opposite coefficient pair maps into the actual centralizer ring.**
The map retains diagonal right multiplication. Native End multiplication
reverses composition, matching the opposite ring without commutativity of \(R\).

Source: derived here.
-/
def diagonalRing (R : Type u) [Ring R] :
    Rᵐᵒᵖ × Rᵐᵒᵖ →+* Subring.centralizer ({retractEndProjector (pairRetract R)} :
      Set (End (ModuleCat.of ℤ (R × R)))) where
  toFun a := ⟨diagonalEnd a, diagonalEnd_mem_centralizer a⟩
  map_zero' := by
    apply Subtype.ext
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1 * 0, x.2 * 0) = (0, 0)
    simp only [mul_zero]
  map_one' := by
    apply Subtype.ext
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1 * 1, x.2 * 1) = x
    simp only [mul_one, Prod.mk.eta]
  map_add' a b := by
    apply Subtype.ext
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1 * (a.1.unop + b.1.unop), x.2 * (a.2.unop + b.2.unop)) =
      (x.1 * a.1.unop + x.1 * b.1.unop, x.2 * a.2.unop + x.2 * b.2.unop)
    rw [mul_add, mul_add]
  map_mul' a b := by
    apply Subtype.ext
    apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1 * (b.1.unop * a.1.unop), x.2 * (b.2.unop * a.2.unop)) =
      ((x.1 * b.1.unop) * a.1.unop, (x.2 * b.2.unop) * a.2.unop)
    rw [mul_assoc, mul_assoc]

/-- **The original integer matrix ring.**
Use \(R=M_2(\mathbb Z)\) with its ordered matrix multiplication.

Source: derived here.
-/
abbrev R := Matrix (Fin 2) (Fin 2) ℤ

/-- **The actual characteristic-four matrix coefficient ring.**
Use \(S=M_2(\mathbb Z/4)\), with the same finite row and column indices.

Source: derived here.
-/
abbrev S := Matrix (Fin 2) (Fin 2) (ZMod 4)

/-- **The actual entrywise matrix reduction is a native ring map.**
Apply the native mapMatrix construction to the integer-to-mod-four ring map.

Source: derived here.
-/
def reduction : R →+* S := (Int.castRingHom (ZMod 4)).mapMatrix

/-- **Every characteristic-four matrix has an actual integer matrix preimage.**
Lift its finite entries using the native integer representative of each ZMod value.

Source: derived here.
-/
theorem reduction_surjective : Function.Surjective reduction := by
  intro y
  refine ⟨Matrix.of (fun i j => (ZMod.cast (y i j) : ℤ)), ?_⟩
  apply Matrix.ext
  intro i j
  change ((ZMod.cast (y i j) : ℤ) : ZMod 4) = y i j
  exact ZMod.intCast_zmod_cast _

/-- **The actual smaller source map is entrywise reduction on integer modules.**
Use the native additive homomorphism of the matrix ring map as an integer-linear map.

Source: derived here.
-/
def smallerReduction : ModuleCat.of ℤ R ⟶ ModuleCat.of ℤ S :=
  ModuleCat.ofHom reduction.toAddMonoidHom.toIntLinearMap

/-- **The actual larger source map reduces both original coordinates.**
This is the componentwise integer-linear map \(R^2\to S^2\).

Source: derived here.
-/
def largerReduction : ModuleCat.of ℤ (R × R) ⟶ ModuleCat.of ℤ (S × S) :=
  ModuleCat.ofHom
    ((reduction.toAddMonoidHom.toIntLinearMap.comp (LinearMap.fst ℤ R R)).prod
      (reduction.toAddMonoidHom.toIntLinearMap.comp (LinearMap.snd ℤ R R)))

/-- **The actual source reductions form a native retract of arrows.**
The original first-coordinate inclusions and retractions commute with both reductions.
Their literal composites are identity on the smaller original modules.

Source: derived here.
-/
def reductionRetractArrow : RetractArrow smallerReduction largerReduction where
  i := Arrow.homMk (pairRetract R).i (pairRetract S).i (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (reduction x, reduction 0) = (reduction x, 0)
    rw [map_zero])
  r := Arrow.homMk (pairRetract R).r (pairRetract S).r (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)
  retract := by
    apply Arrow.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl

/-- **The noncommutative coefficient pairs reduce through their native opposite ring maps.**
Apply the opposite reduction independently to the two original diagonal coefficients.

Source: derived here.
-/
def coefficientReduction : Rᵐᵒᵖ × Rᵐᵒᵖ →+* Sᵐᵒᵖ × Sᵐᵒᵖ :=
  (RingHom.op reduction).prodMap (RingHom.op reduction)

/-- **The original source diagonal coefficient action is the actual integer-matrix action.**
Its target is the centralizer of the supplied left endpoint retract.

Source: derived here.
-/
def sourceCoefficients :
    Rᵐᵒᵖ × Rᵐᵒᵖ →+* Subring.centralizer
      ({retractEndProjector reductionRetractArrow.left} :
        Set (End (ModuleCat.of ℤ (R × R)))) := diagonalRing R

/-- **The actual reduced coefficient action uses the right endpoint retract.**
It retains the original mod-four matrix diagonal endomorphisms.

Source: derived here.
-/
def reducedCoefficients :
    Sᵐᵒᵖ × Sᵐᵒᵖ →+* Subring.centralizer
      ({retractEndProjector reductionRetractArrow.right} :
        Set (End (ModuleCat.of ℤ (S × S)))) := diagonalRing S

/-- **The actual larger coefficient square follows from ordered matrix reduction.**
Right multiplication followed by entrywise reduction is the same original
map as reduction followed by right multiplication by the reduced coefficient.

Source: derived here.
-/
theorem larger_coefficient_square (a : Rᵐᵒᵖ × Rᵐᵒᵖ) :
    (sourceCoefficients a).val.asHom ≫ largerReduction =
      largerReduction ≫ (reducedCoefficients (coefficientReduction a)).val.asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (reduction (x.1 * a.1.unop), reduction (x.2 * a.2.unop)) =
    (reduction x.1 * reduction a.1.unop, reduction x.2 * reduction a.2.unop)
  rw [map_mul, map_mul]

/-- **The actual smaller source reduction is epic without an isomorphism premise.**
Its native module morphism is surjective by the original integer matrix preimages.

Source: derived here.
-/
instance smallerReduction_epi : Epi smallerReduction :=
  (ModuleCat.epi_iff_surjective _).2 reduction_surjective

/-- **The actual coefficient reduction is nonfaithful.**
The nonzero opposite coefficient pair \((4I,0)\) reduces to zero.

Source: derived here.
-/
theorem coefficientReduction_not_injective : ¬ Function.Injective coefficientReduction := by
  intro h
  have hz : coefficientReduction (MulOpposite.op (4 : R), 0) = coefficientReduction 0 := by
    decide
  exact (by decide : (MulOpposite.op (4 : R), (0 : Rᵐᵒᵖ)) ≠ 0) (h hz)

/-- **Reduction retains genuinely noncommutative ordered matrix products.**
The original \(E_{12}E_{21}\) and \(E_{21}E_{12}\) have distinct mod-four matrix images.

Source: derived here.
-/
theorem reduced_matrix_orders_distinct :
    reduction ((!![0, 1; 0, 0] : R) * !![0, 0; 1, 0]) ≠
      reduction ((!![0, 0; 1, 0] : R) * !![0, 1; 0, 0]) := by
  decide

local instance leftLargeCoefficients :
    Module (Rᵐᵒᵖ × Rᵐᵒᵖ)ᵐᵒᵖ
      (ModuleCat.of ℤ (R × R) ⟶ ModuleCat.of ℤ S) :=
  largerSourceCoefficients reductionRetractArrow.left (ModuleCat.of ℤ S) sourceCoefficients

local instance leftSmallCoefficients :
    Module (Rᵐᵒᵖ × Rᵐᵒᵖ)ᵐᵒᵖ (ModuleCat.of ℤ R ⟶ ModuleCat.of ℤ S) :=
  smallerSourceCoefficients reductionRetractArrow.left (ModuleCat.of ℤ S) sourceCoefficients

local instance rightLargeCoefficients :
    Module (Rᵐᵒᵖ × Rᵐᵒᵖ)ᵐᵒᵖ
      (ModuleCat.of ℤ (S × S) ⟶ ModuleCat.of ℤ S) :=
  largerSourceCoefficients reductionRetractArrow.right (ModuleCat.of ℤ S)
    (reducedCoefficients.comp coefficientReduction)

local instance rightSmallCoefficients :
    Module (Rᵐᵒᵖ × Rᵐᵒᵖ)ᵐᵒᵖ (ModuleCat.of ℤ S ⟶ ModuleCat.of ℤ S) :=
  smallerSourceCoefficients reductionRetractArrow.right (ModuleCat.of ℤ S)
    (reducedCoefficients.comp coefficientReduction)

/-- **The actual original quotient-Hom comparison is injective for the nonfaithful coefficients.**
Apply the general epic-small-source result to the original matrix reduction.
The coefficient-ring reduction itself is not injective.

Source: derived here.
-/
theorem reduction_source_quotient_injective :
    Function.Injective (sourceQuotientComparison reductionRetractArrow
      sourceCoefficients reducedCoefficients coefficientReduction larger_coefficient_square
      (ModuleCat.of ℤ S)) :=
  sourceQuotientComparison_injective reductionRetractArrow
    sourceCoefficients reducedCoefficients coefficientReduction larger_coefficient_square
    (ModuleCat.of ℤ S)

/-- **The actual nonzero quotient witness is a first-coordinate matrix row.**
Use \((x,y)\mapsto xE_{11}\) on the original reduced source.

Source: derived here.
-/
def firstRow : ModuleCat.of ℤ (S × S) ⟶ ModuleCat.of ℤ S :=
  ModuleCat.ofHom ((rightZ (!![1, 0; 0, 0] : S)).comp (LinearMap.fst ℤ S S))

/-- **The original reduced row gives a nonzero native quotient class.**
Its actual restriction evaluates the identity matrix to \(E_{11}\ne0\).

Source: derived here.
-/
theorem firstRow_quotient_ne_zero :
    (Submodule.Quotient.mk firstRow :
      (ModuleCat.of ℤ (S × S) ⟶ ModuleCat.of ℤ S) ⧸
        (restrictSourceCoefficients reductionRetractArrow.right (ModuleCat.of ℤ S)
          (reducedCoefficients.comp coefficientReduction)).ker) ≠ 0 := by
  intro h
  have hr := congrArg
    (sourceCoefficientsQuotientEquiv reductionRetractArrow.right (ModuleCat.of ℤ S)
      (reducedCoefficients.comp coefficientReduction)) h
  rw [map_zero] at hr
  change (pairRetract S).i ≫ firstRow = 0 at hr
  have hv := congrArg
    (fun f : ModuleCat.of ℤ S ⟶ ModuleCat.of ℤ S => f.hom (1 : S)) hr
  change (1 : S) * !![1, 0; 0, 0] = 0 at hv
  exact (by decide : (!![1, 0; 0, 0] : S) ≠ 0) (by simpa only [one_mul] using hv)

/-- **The original matrix quotient witness survives the actual source comparison.**
The injective native quotient map preserves the nonzero first-coordinate row class.

Source: derived here.
-/
theorem firstRow_quotient_comparison_ne_zero :
    sourceQuotientComparison reductionRetractArrow
      sourceCoefficients reducedCoefficients coefficientReduction larger_coefficient_square
      (ModuleCat.of ℤ S) (Submodule.Quotient.mk firstRow) ≠ 0 := by
  intro h
  apply firstRow_quotient_ne_zero
  apply reduction_source_quotient_injective
  simpa only [map_zero] using h

/-- **The original integer multiplication-by-four map is linear.**
Use the actual \(\mathbb Z\)-linear map \(x\mapsto4x\).

Source: derived here.
-/
def four : ℤ →ₗ[ℤ] ℤ where
  toFun x := 4 * x
  map_add' x y := mul_add _ _ _
  map_smul' r x := by
    change (4 : ℤ) * (r * x) = r * (4 * x)
    ring

/-- **The actual integer multiplication-by-four map is injective.**
The original equality \(4x=4y\) implies \(x=y\), with no regularity hypothesis supplied.

Source: derived here.
-/
theorem four_injective : Function.Injective four := by
  intro x y h
  change (4 : ℤ) * x = 4 * y at h
  omega

/-- **The original scalar-change tensor has a genuine identity-valued witness.**
Use \(1\otimes1\in(\mathbb Z/4)\otimes_{\mathbb Z}\mathbb Z\).

Source: derived here.
-/
def tensorWitness : ZMod 4 ⊗[ℤ] ℤ := (1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ)

/-- **The native tensor map is the actual tensor of multiplication by four.**
Tensor the identity of \(\mathbb Z/4\) with the original integer map.

Source: derived here.
-/
def tensorFour : ZMod 4 ⊗[ℤ] ℤ →ₗ[ℤ] ZMod 4 ⊗[ℤ] ℤ :=
  TensorProduct.map (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4) four

/-- **The original tensor witness is nonzero.**
The native right-unit chart sends \(1\otimes1\) to \(1\ne0\) in \(\mathbb Z/4\).

Source: derived here.
-/
theorem tensorWitness_ne_zero : tensorWitness ≠ 0 := by
  intro h
  have hr := congrArg (TensorProduct.rid ℤ (ZMod 4)) h
  rw [tensorWitness, TensorProduct.rid_tmul, one_smul, map_zero] at hr
  exact (by decide : (1 : ZMod 4) ≠ 0) hr

/-- **The actual tensor map kills the nonzero original witness.**
The native right-unit chart reads \(1\otimes4\) as \(4\cdot1=0\) in \(\mathbb Z/4\).

Source: derived here.
-/
theorem tensorFour_witness_zero : tensorFour tensorWitness = 0 := by
  apply (TensorProduct.rid ℤ (ZMod 4)).injective
  change (TensorProduct.rid ℤ (ZMod 4))
      ((1 : ZMod 4) ⊗ₜ[ℤ] (4 : ℤ)) = (TensorProduct.rid ℤ (ZMod 4)) 0
  rw [TensorProduct.rid_tmul, map_zero]
  decide

/-- **The native scalar-change tensor fails to preserve the original injection.**
Multiplication by four is injective on \(\mathbb Z\), while its actual tensor
map with \(\mathbb Z/4\) is not injective, witnessed by \(1\otimes1\ne0\).

Source: derived here.
-/
theorem tensorFour_not_injective : ¬ Function.Injective tensorFour := by
  intro h
  apply tensorWitness_ne_zero
  apply h
  exact tensorFour_witness_zero.trans (map_zero tensorFour).symm

end NonflatSourceRetractCoefficients
