/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactPostcompositionArrowDefects
public import MathlibExtTest.Algebra.Homology.FixedSourceKernelTargetReductionTests
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Nonzero native homology of the original comparison kernel sequence under nonflat coefficients

Keep the original integral matrix source retract and its actual weighted
Hom comparison \(V=v^*\), using its canonical underlying integer-linear map.
It is injective before changing coefficients. A nonzero pure tensor of its
original second-coordinate kernel row is killed after scalar extension to
\(\mathbb Z/4\).

Thus the original mapped kernel sequence has genuinely nonzero native homology.
Its actual cokernel-of-kernel-comparison model retains the same witness.
Exact faithful restriction of scalars preserves this original nonflat defect.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open NonflatSourceRetractCoefficients NonflatKernelBlockMatrix
open MathlibExtTest.FixedSourceKernelTargetReduction
open scoped TensorProduct ChangeOfRings

namespace MathlibExtTest.NonflatOriginalComparisonSequence

/-- **The original comparison group is the actual integral matrix-source Hom group.**
Its objects are the published \(R=M_2(\mathbb Z)\) pair and target, with
native integer-module morphisms and their original additive group.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
abbrev H := ModuleCat.of ℤ (R × R) ⟶ ModuleCat.of ℤ R

/-- **The original weighted comparison is canonically integer-linear on the same group.**
Reinterpret the original opposite-coefficient-linear \(v^*\) through its
native additive Hom map, retaining the actual original source arrow.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
def originalComparison : H →ₗ[ℤ] H := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  exact (largerSourceComparison (weightedPairArrow R) (diagonalRing R) (diagonalRing R)
    (RingHom.id _) (weightedPair_coefficient_square R) (ModuleCat.of ℤ R)).toAddMonoidHom.
      toIntLinearMap

/-- **The actual comparison module arrow has its original integral domain and codomain.**
Use the canonical integer-linear original comparison on \(H\), before
applying any coefficient functor or forming a kernel sequence.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
def originalArrow : Arrow (ModuleCat.{0} ℤ) := Arrow.mk (ModuleCat.ofHom originalComparison)

/-- **The actual original integral comparison is injective.**
This is the published weighted comparison injectivity on the same original
matrix Hom group, now read through its canonical underlying integer map.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
theorem originalComparison_injective : Function.Injective originalComparison := by
  exact integer_whole_comparison_injective

/-- **The actual original module comparison arrow is monic.**
Native module monicity is the just-proved original injectivity.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
instance originalArrow_mono : Mono originalArrow.hom :=
  (ModuleCat.mono_iff_injective _).2 originalComparison_injective

/-- **The original row is the actual nonzero second-coordinate integral matrix kernel map.**
Take the published original \(b\in\ker R\) before target reduction.
Its underlying morphism remains in the same original Hom group \(H\).

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
def originalRow : H := beforeKernel.val

/-- **The actual original comparison reads four times the original kernel row.**
The published weighted source formula gives \(Vb=4b\) on its actual
restriction-kernel element, retaining the same source retract and target.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
theorem originalComparison_row : originalComparison originalRow = (4 : ℤ) • originalRow := by
  letI := largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  letI := smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)
  exact weightedPair_kernel_reader (T := R) beforeKernel

/-- **The original integer evaluation reads one on the original matrix kernel row.**
Evaluate \(f\in H\) at \((0,1_R)\), then take its upper-right matrix entry.
This is the actual native additive reader reinterpreted as integer-linear.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
def originalIntegerReader : H →ₗ[ℤ] ℤ :=
  (AddMonoidHom.mk' (fun f : H => f.hom (0, (1 : R)) 0 1)
    (fun f g => rfl)).toIntLinearMap

/-- **The actual original row has integer reader equal to one.**
Its original matrix coordinate is \(E_{12}\), whose upper-right entry is one.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract.

Source: derived here.
-/
theorem originalIntegerReader_row : originalIntegerReader originalRow = 1 := by
  change beforeKernel.val.hom (0, (1 : R)) 0 1 = 1
  rw [beforeKernel_coordinate]
  rfl

/-- **The actual scalar change is the original integer ring map to mod four.**
Use native \(\mathbb Z\to\mathbb Z/4\) and its exact original ring operations.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
def scalarMap : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)

/-- **The original nonflat coefficient is native scalar extension along this ring map.**
It acts on the actual original integer module arrow and its native kernel
sequence; exactness of this coefficient is not assumed.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
def T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 4) := ModuleCat.extendScalars scalarMap

local instance tensor_additive : T.Additive :=
  (ModuleCat.extendRestrictScalarsAdj scalarMap).left_adjoint_additive

local instance tensor_preservesColimits : PreservesColimits T :=
  (ModuleCat.extendRestrictScalarsAdj scalarMap).leftAdjoint_preservesColimits

/-- **The actual original kernel row supplies a pure tensor in the mapped original domain.**
Use \(1\otimes b\) in the native scalar extension of the original Hom group,
with the literal original \(b\) and ring map unchanged.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
def tensorRow : T.obj (ModuleCat.of ℤ H) :=
  (1 : ZMod 4) ⊗ₜ[ℤ, scalarMap] originalRow

/-- **The actual original pure tensor is nonzero.**
Its native tensor evaluation by the original integer reader gives the
published nonzero \(1\otimes1\) tensor witness.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
theorem tensorRow_ne_zero : tensorRow ≠ 0 := by
  have h : (T.map (ModuleCat.ofHom originalIntegerReader)).hom tensorRow =
      tensorWitness := by
    change (1 : ZMod 4) ⊗ₜ[ℤ, scalarMap] (originalIntegerReader originalRow) = tensorWitness
    rw [originalIntegerReader_row]
    rfl
  intro hz
  have he := congrArg (T.map (ModuleCat.ofHom originalIntegerReader)).hom hz
  rw [h, map_zero] at he
  exact tensorWitness_ne_zero he

/-- **The actual mapped original comparison kills the nonzero tensor row.**
The original \(Vb=4b\) identity and native tensor balancing move the four
to the \(\mathbb Z/4\) factor, where it kills the literal unit.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
theorem tensorRow_comparison_zero : (T.map originalArrow.hom).hom tensorRow = 0 := by
  change (ModuleCat.extendScalars scalarMap).map (ModuleCat.ofHom originalComparison)
    ((1 : ZMod 4) ⊗ₜ[ℤ, scalarMap] originalRow) = 0
  rw [ModuleCat.ExtendScalars.map_tmul, originalComparison_row,
    ← TensorProduct.smul_tmul, show (4 : ℤ) • (1 : ZMod 4) = 0 by decide,
    TensorProduct.zero_tmul]

/-- **The nonzero tensor is an actual kernel element of the mapped original arrow.**
Its native linear-map kernel membership is the just-proved original
mapped comparison equation, with no supplied kernel model.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
def mappedKernelRow : (T.map originalArrow.hom).hom.ker :=
  ⟨tensorRow, tensorRow_comparison_zero⟩

/-- **The actual mapped original linear kernel element is nonzero.**
Forgetting its native kernel membership returns the original nonzero tensor row.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
theorem mappedKernelRow_ne_zero : mappedKernelRow ≠ 0 := by
  intro h
  exact tensorRow_ne_zero (congrArg Subtype.val h)

/-- **The actual mapped original categorical kernel is not zero.**
Native module kernel/range isomorphisms retain the nonzero original tensor
kernel element. A zero categorical kernel would force its underlying
module to be subsingleton, contradicting that element.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
theorem mappedKernel_not_isZero : ¬ IsZero (kernel (T.map originalArrow.hom)) := by
  intro h
  have hp := h.of_iso (ModuleCat.kernelIsoKer (T.map originalArrow.hom)).symm
  letI := ModuleCat.subsingleton_of_isZero hp
  exact mappedKernelRow_ne_zero (Subsingleton.elim _ _)

/-- **The original kernel comparison is zero because the original comparison is monic.**
The original kernel is zero, and the actual additive tensor coefficient
preserves zero objects. Its native kernel comparison therefore has zero source.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
theorem original_kernelComparison_zero : kernelComparison originalArrow.hom T = 0 := by
  have h : IsZero (kernel originalArrow.hom) := isZero_kernel_of_mono originalArrow.hom
  have ht : IsZero (T.obj (kernel originalArrow.hom)) := by
    rw [IsZero.iff_id_eq_zero] at h ⊢
    simpa only [T.map_id, T.map_zero] using congrArg T.map h
  exact ht.eq_of_src _ _

/-- **The original mapped kernel-sequence homology has its actual mapped kernel model.**
Its native cokernel-of-comparison model reduces, through the proven zero
original kernel comparison, to the actual \(\ker(TV)\).

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
def originalKernelSequenceDefectIso :
    (kernelSequenceDefectFunctor T).obj originalArrow ≅ kernel (T.map originalArrow.hom) := by
  have e : cokernel (kernelComparison originalArrow.hom T) ≅
      kernel (T.map originalArrow.hom) := by
    simpa only [original_kernelComparison_zero] using
      (cokernelZeroIsoTarget (X := T.obj (kernel originalArrow.hom))
        (Y := kernel (T.map originalArrow.hom)))
  exact kernelSequenceDefectComparisonIso T originalArrow ≪≫ e

/-- **The actual original mapped kernel-sequence homology is genuinely nonzero.**
The canonical defect model is the actual mapped original kernel, containing
the proved nonzero tensor row. This witnesses nonflatness on the original sequence.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
theorem originalKernelSequenceDefect_not_isZero :
    ¬ IsZero ((kernelSequenceDefectFunctor T).obj originalArrow) := by
  intro h
  exact mappedKernel_not_isZero (h.of_iso originalKernelSequenceDefectIso.symm)

/-- **The exact target step is the actual native restriction of mod-four scalars.**
Use the same original scalar map. Native adjunctions make this target step
additive, faithful and both finite-limit and finite-colimit preserving.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
def E : ModuleCat.{0} (ZMod 4) ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars scalarMap

local instance exact_additive : E.Additive := inferInstance
local instance exact_faithful : E.Faithful := inferInstance
local instance exact_preservesLimits : PreservesLimits E :=
  (ModuleCat.extendRestrictScalarsAdj scalarMap).rightAdjoint_preservesLimits
local instance exact_preservesColimits : PreservesColimits E :=
  (ModuleCat.restrictCoextendScalarsAdj scalarMap).leftAdjoint_preservesColimits

/-- **The actual exact faithful target step retains the same original nonflat homology defect.**
Native exact postcomposition and its reflection law preserve the nonzero
original kernel-sequence homology of the actual tensor coefficient.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
theorem exactTarget_originalKernelDefect_not_isZero :
    ¬ IsZero ((kernelSequenceDefectFunctor (T ⋙ E)).obj originalArrow) := by
  intro h
  exact originalKernelSequenceDefect_not_isZero
    ((kernelSequenceDefectExactPost_isZero_iff T E originalArrow).mp h)

/-- **The actual right-exact tensor coefficient has zero original cokernel-sequence defect.**
Its native left adjunction preserves colimits, so the actual cokernel
comparison is an isomorphism and the original cokernel-sequence homology is zero.

Here \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\), and \(V=v^*:H\to
H\) is the original weighted source comparison. Its original second-coordinate row is \(b\),
read from the fixed integral source retract. The ring map is \(\phi:\mathbb Z\to\mathbb Z/4\);
\(T=\operatorname{extendScalars}(\phi)\) is the actual additive tensor coefficient and
\(E=\operatorname{restrictScalars}(\phi)\) the actual exact faithful target coefficient. The
nonzero pure tensor is \(1\otimes b\).

Source: derived here.
-/
theorem originalCokernelSequenceDefect_isZero :
    IsZero ((cokernelSequenceDefectFunctor T).obj originalArrow) :=
  cokernelSequenceDefect_isZero T originalArrow

/-- **The actual mapped original comparison is not monic.**
Let \(R=M_2(\mathbb Z)\), \(H=\operatorname{Hom}_{\mathbb Z}(R\times R,R)\),
and \(T=\operatorname{extendScalars}(\mathbb Z\to\mathbb Z/4)\). The actual
original comparison \(V:H\to H\) kills the nonzero original tensor \(1\otimes b\)
after \(T\), so its mapped module arrow is not monic.

Source: derived here.
-/
theorem mappedOriginalComparison_not_mono : ¬ Mono (T.map originalArrow.hom) := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective (T.map originalArrow.hom)).mp inferInstance
  exact tensorRow_ne_zero
    (hi (tensorRow_comparison_zero.trans (map_zero (T.map originalArrow.hom)).symm))

/-- **The original canonical range-to-cokernel comparison sequence does not split.**
For the same actual integral \(V\), its range restriction is an isomorphism
by original injectivity and native range surjectivity. A splitting of its
canonical short exact range/cokernel sequence would make the range inclusion
split monic after additive \(T\). Their composite would make \(TV\) monic,
contradicting the nonzero original tensor witness.

Set \(R=M_2( \mathbb Z)\) and \(H= \operatorname{Hom}_{ \mathbb Z}(R \times R,R)\), with its
native integer module structure. The original comparison is \(V=
\operatorname{originalComparison}:H \to_{ \mathbb Z}H\), precomposition by the original
weighted source \(v(x,y)=(x,4y)\). Let \(T= \operatorname{extendScalars}( \mathbb Z \to
\operatorname{ZMod}4)\) be the actual additive tensor functor.

The native canonical sequence is \( \mathcal S(V)=( \operatorname{im}V \hookrightarrow H \to
\operatorname{coker}( \operatorname{im}V \hookrightarrow H))\), whose last object has the
preferred original \( \operatorname{coker}V\) model. The literal conclusion is \( \neg
\operatorname{Nonempty}( \mathcal S(V). \operatorname{Splitting})\).

Source: derived here.
-/
theorem originalRangeCokernelSequence_not_split :
    ¬ Nonempty ((moduleRangeCokernelSequenceFunctor.obj originalArrow).Splitting) := by
  rintro ⟨s⟩
  letI : Mono (moduleRangeRestrictArrowFunctor.obj originalArrow).hom :=
    (ModuleCat.mono_iff_injective _).2
      ((LinearMap.injective_rangeRestrict_iff originalComparison).2
        originalComparison_injective)
  letI : IsIso (moduleRangeRestrictArrowFunctor.obj originalArrow).hom := inferInstance
  letI : IsSplitMono (T.map (moduleRangeSubtypeArrowFunctor.obj originalArrow).hom) :=
    (s.map T).isSplitMono_f
  haveI : Mono (T.map originalArrow.hom) := by
    rw [← moduleRangeRestrict_subtype originalArrow, T.map_comp]
    infer_instance
  exact mappedOriginalComparison_not_mono inferInstance

end MathlibExtTest.NonflatOriginalComparisonSequence
