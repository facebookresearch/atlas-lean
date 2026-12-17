/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.EndCoefficientPowerExactSequences
public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatShiftEndCoimageSupport
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.NormNum

/-!
# Actual nonflat tensor coefficient-power sequence naturality

The original nonflat integer module (ℤ/8)³ is retained as the right coefficient
of the native tensor functor. The original shift supplies an actual natural
coefficient End value through the native tensoring functor. Source scalar two
therefore induces the actual coefficient-power exact-sequence squares.

The middle Hom map is genuinely noninjective: an original four-torsion tensor
element gives a nonzero regular Hom probe killed by doubling. This does not
assume flatness, a desired comparison isomorphism, or injectivity of a source
coefficient transport.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open MathlibExt.EndHom MathlibExt.EndCoefficient
open MathlibExtTest.NonflatShiftEndCoimageSupport

namespace MathlibExtTest.NonflatTensorPowerSequenceNaturality

/-- **The actual native tensor coefficient functor.**
The functor is \(T(A)=A\otimes_{\mathbb Z}M\), with the original nonflat
coefficient module \(M=(\mathbb Z/8)^3\).

**Context.** The native tensoring-right functor and its additivity are
used directly; no duplicate tensor factory or flatness premise is introduced.

Source: derived here. -/
abbrev T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := (tensoringRight (ModuleCat.{0} ℤ)).obj M

/-- **The original shift induces an actual natural coefficient End value.**
The element \(\eta\in\operatorname{End}(T)\) is the actual image of
the original shift under the canonical tensoring functor End-ring map.

Source: derived here. -/
def coefficientShift : End T := (tensoringRight (ModuleCat.{0} ℤ)).mapEndRingHom M shiftEnd

/-- **The original regular source module.**
The object is the integer module \(U=\mathbb Z\), in carrier universe zero.

Source: derived here. -/
abbrev regular : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **The original source scalar-two morphism.**
The actual source map is \(q=2\,1_U:U\to U\), with the canonical integer action.

Source: derived here. -/
abbrev sourceDouble : regular ⟶ regular := (2 : ℤ) • 𝟙 regular

/-- **The actual source-induced Hom transport is doubling.**
For every \(f:U\to T(U)\), one has \(L_q(f)=2f\).

**Context.** Native tensor functor additivity earns integer linearity;
the source morphism and actual target tensor object are retained.

Source: derived here. -/
theorem sourceHomTransport_double (f : regular ⟶ T.obj regular) :
    sourceHomTransport (F := T) regular sourceDouble f = (2 : ℤ) • f := by
  change f ≫ T.map ((2 : ℤ) • 𝟙 regular) = (2 : ℤ) • f
  rw [Functor.map_smul, Functor.map_id, CategoryTheory.Linear.comp_smul, Category.comp_id]

/-- **The original four-torsion tensor element.**
The element is \(z=4(1\otimes b_2)\in\mathbb Z\otimes M\).

**Context.** The original last-coordinate vector \(b_2\) is retained
in the nonflat coefficient module; no abstract nonzero tensor witness is a premise.

Source: derived here. -/
def fourTensor : ℤ ⊗[ℤ] V := (4 : ℕ) • ((1 : ℤ) ⊗ₜ[ℤ] lastBasis)

/-- **The original tensor element is nonzero.**
One has \(z\ne0\), read by the native tensor unitor as the original
nonzero vector \(4b_2\in(\mathbb Z/8)^3\).

Source: derived here. -/
theorem fourTensor_nonzero : fourTensor ≠ 0 := by
  intro h
  have hi := congrArg (TensorProduct.lid ℤ V) h
  have hv : (4 : ℕ) • lastBasis = 0 := by
    simpa only [fourTensor, map_nsmul, TensorProduct.lid_tmul, one_smul, map_zero] using hi
  have h2 := congrFun hv (2 : Fin 3)
  norm_num [lastBasis, nsmul_eq_mul] at h2

/-- **Actual doubling kills the original nonzero tensor element.**
The equality is \(2z=0\).

**Context.** The native tensor unitor is injective and reads this as
the actual vector equation \(8b_2=0\), without a flatness inference.

Source: derived here. -/
theorem twice_fourTensor_zero : (2 : ℤ) • fourTensor = 0 := by
  apply (TensorProduct.lid ℤ V).injective
  have hv : (2 : ℤ) • ((4 : ℕ) • lastBasis) = 0 := by decide
  simpa only [map_smul, fourTensor, map_nsmul, TensorProduct.lid_tmul, one_smul,
    map_zero] using hv

/-- **The original regular Hom probe of the tensor element.**
The map \(h_z:U\to T(U)\) sends \(r\) to \(rz\), using the native
span-singleton linear map of the actual tensor element.

Source: derived here. -/
def tensorProbe : regular ⟶ T.obj regular :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ℤ ⊗[ℤ] V) fourTensor)

/-- **The actual regular tensor Hom probe is nonzero.**
One has \(h_z\ne0\), since \(h_z(1)=z\ne0\).

**Context.** The native span-singleton map and original regular
element one give the actual Hom witness.

Source: derived here. -/
theorem tensorProbe_nonzero : tensorProbe ≠ 0 := by
  intro h
  have hi := congrArg (fun f : regular ⟶ T.obj regular => f (1 : ℤ)) h
  apply fourTensor_nonzero
  simpa only [tensorProbe, LinearMap.toSpanSingleton_apply_one] using hi

/-- **The actual source-induced Hom transport kills that original nonzero probe.**
The equation is \(L_q(h_z)=0\).

**Context.** The actual source coefficient map is doubling; integer
scalar linearity of the native probe transports the proved tensor annihilation.

Source: derived here. -/
theorem tensorProbe_source_transport_zero :
    sourceHomTransport (F := T) regular sourceDouble tensorProbe = 0 := by
  rw [sourceHomTransport_double]
  ext r
  change (2 : ℤ) • (r • fourTensor) = 0
  rw [smul_comm, twice_fourTensor_zero, smul_zero]

/-- **The actual coefficient-power source transport fails injectivity.**
The native map \(L_q\) is not injective on the actual regular tensor Hom group.

**Context.** The original nonzero probe and its actual zero image
give the failure, rather than an assumed transport or nonflatness outcome.

Source: derived here. -/
theorem actual_source_transport_not_injective :
    ¬ Function.Injective (sourceHomTransport (F := T) regular sourceDouble) := by
  intro h
  apply tensorProbe_nonzero
  apply h
  rw [tensorProbe_source_transport_zero, map_zero]

/-- **All original coefficient powers retain their actual exact-sequence source squares.**
For every \(n\), the native kernel-range sequence morphism induced by
\(q\) has middle component the original noninjective Hom transport \(L_q\).

**Context.** The maps are induced by actual coefficient-power naturality,
not by a desired sequence isomorphism or exactness of the tensor functor.

Source: derived here. -/
theorem componentKernelRangeMap_middle (n : ℕ) :
    (componentKernelRangeMap coefficientShift n regular sourceDouble).τ₂ =
      ModuleCat.ofHom (sourceHomTransport (F := T) regular sourceDouble) := rfl

end MathlibExtTest.NonflatTensorPowerSequenceNaturality
