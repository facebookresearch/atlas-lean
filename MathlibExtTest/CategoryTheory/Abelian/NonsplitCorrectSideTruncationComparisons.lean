/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationCoefficientNatIsos
public import MathlibExtTest.CategoryTheory.Abelian.NonsplitIntegralHomTensorBoundary
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Genuine nonexact coefficient functors on the correct truncation sides

The coefficient object is the actual integral cokernel of four from the reviewed
nonsplit client. Hom out of this object preserves kernels, but does not send the
original epic cokernel projection to an epic map. Thus it gives the full upper
smart-truncation comparison, without right exactness. The actual nonflat modular
tensor functor preserves cokernels, but sends the original monomorphism four to
a nonmonomorphism. It gives the full lower comparison, without left exactness.

Source: actual nonsplit integer maps and nonzero Ext class, native representable
limit preservation, native tensor colimit preservation, and the proved full
one-sided coefficient/truncation comparisons. No two-sided exactness is assumed.
-/

@[expose] public section

namespace CategoryTheory.NonsplitCorrectSideTruncationComparisons

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open Opposite CochainComplex
open NonsplitIntegralHomTensorBoundary

local instance : HasExt.{0} (ModuleCat.{0} ℤ) :=
  hasExt_of_enoughInjectives (ModuleCat.{0} ℤ)

/-- **The actual original cokernel coefficient source.**
In `ModuleCat.{0} ℤ`, with original `i(x)=4x`, the object and projection are
\[
  X=\operatorname{coker}(4),\qquad q:\mathbb Z\to X.
\]
Both are the original native cokernel data of the reviewed nonsplit sequence.

Source: the actual `integralSequence.X₃` and native cokernel projection. -/
noncomputable abbrev X : ModuleCat.{0} ℤ := integralSequence.X₃

noncomputable abbrev q : U ⟶ X := integralSequence.g

/-- **The actual cokernel projection is epic.**
For the original `q : ℤ ⟶ coker(4)` in `ModuleCat ℤ`,
\[
  \operatorname{Epi}(q).
\]

Source: native epimorphic cokernel projection from the actual short exact sequence. -/
instance : Epi q := integralSequence_shortExact.epi_g

/-- **Every actual map from the integral cokernel to integers is zero.**
For the original `X=coker(4)`, native `U=ℤ`, and any `r : X ⟶ U`,
\[
  r=0.
\]
The proof uses the original epic projection and nonzero integer scalar cancellation.

Source: native cokernel condition, original four map, and integer linearity. -/
lemma originalCokernel_toIntegers_zero (r : X ⟶ U) : r = 0 := by
  apply (cancel_epi q).1
  rw [Limits.comp_zero]
  have hc : fourEmbedding ≫ (q ≫ r) = 0 := by
    rw [← Category.assoc, cokernel.condition, Limits.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  have hn := congrArg (fun f : U ⟶ U ↦ f n) hc
  change (q ≫ r) ((4 : ℤ) • n) = 0 at hn
  rw [(q ≫ r).hom.map_smul] at hn
  change 4 * (q ≫ r) n = 0 at hn
  change (q ≫ r) n = 0
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (hn.trans (mul_zero 4).symm)

/-- **The actual integral cokernel has nonzero identity.**
For the original `X=coker(4)` in `ModuleCat ℤ`,
\[
  1_X\ne0.
\]
The already-proved original nonzero Ext class cannot survive precomposition by zero.

Source: the reviewed `firstBoundary ≠ 0` and native degree-zero Ext identity composition. -/
lemma originalCokernel_id_ne_zero : (𝟙 X : X ⟶ X) ≠ 0 := by
  intro h
  have hz : firstBoundary = 0 := by
    calc
      firstBoundary = (Ext.mk₀ (𝟙 X)).comp firstBoundary (zero_add 1) :=
        (Ext.mk₀_id_comp firstBoundary).symm
      _ = 0 := by rw [h, Ext.mk₀_zero, Ext.zero_comp]
  exact firstBoundary_ne_zero hz

/-- **Actual Hom coefficient functor from the nonsplit cokernel.**
For the original `X=coker(4)` in `ModuleCat ℤ`, the coefficient functor is
\[
  F_X(Y)=\operatorname{Hom}_{\mathbb Z}(X,Y).
\]
Its target is the native `AddCommGrpCat`, and it preserves limits by representability.

Source: native `preadditiveCoyoneda.obj (op X)` and its native limit-preserving instance. -/
noncomputable abbrev homCoefficient : ModuleCat.{0} ℤ ⥤ AddCommGrpCat :=
  preadditiveCoyoneda.obj (op X)

/-- **The actual Hom functor does not preserve the original epic projection.**
For original epic `q : ℤ ⟶ X=coker(4)`, the native coefficient image satisfies
\[
  \neg\operatorname{Epi}(\operatorname{Hom}(X,q)).
\]
The identity of `X` has no original Hom lift because every map `X ⟶ ℤ` is zero.

Source: native AddCommGrp epicity/surjectivity and the actual original integer-map obstruction. -/
lemma homCoefficient_map_q_not_epi : ¬ Epi (homCoefficient.map q) := by
  intro hq
  have hs := (AddCommGrpCat.epi_iff_surjective (homCoefficient.map q)).1 hq
  obtain ⟨r, hr⟩ := hs (𝟙 X)
  change r ≫ q = 𝟙 X at hr
  rw [originalCokernel_toIntegers_zero r, Limits.zero_comp] at hr
  exact originalCokernel_id_ne_zero hr.symm

/-- **The actual Hom coefficient gives the full upper truncation isomorphism.**
For the original nonsplit `X=coker(4)`, any actual integer cochain
`K : CochainComplex (ModuleCat ℤ) ℤ`, and cut `n`,
\[
  F_X(\tau_{\le n}K)\xrightarrow{\sim}\tau_{\le n}(F_XK).
\]
This uses kernel preservation; right exactness of `F_X` is neither assumed nor true here.

Source: native representable limit preservation and the full actual upper comparison theorem. -/
lemma isIso_homCoefficient_upperSmart (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (n : ℤ) :
    IsIso (upperSmartCoefficientMorphism K homCoefficient n) :=
  isIso_upperSmartCoefficientMorphism K homCoefficient n

/-- **Actual nonflat modular tensor coefficient functor.**
For the reviewed actual `T=(ZMod 4)²` in `ModuleCat ℤ`, the native functor is
\[
  G_T(Y)=Y\otimes_{\mathbb Z}T.
\]
It preserves colimits as a native monoidal left adjoint, while flatness is not supplied.

Source: native `tensorRight T` in the closed symmetric integer-module category. -/
abbrev tensorCoefficient : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorRight T

/-- **The actual tensor coefficient does not preserve the original monomorphism.**
For original monic `i(x)=4x` and actual `T=(ZMod 4)²`,
\[
  \neg\operatorname{Mono}(G_T(i)).
\]

Source: the reviewed actual zero tensor map and original nonflat counterexample. -/
lemma tensorCoefficient_map_four_not_mono : ¬ Mono (tensorCoefficient.map fourEmbedding) :=
  tensor_fourEmbedding_not_mono

/-- **The actual nonflat tensor coefficient gives the full lower truncation isomorphism.**
For any actual integer cochain `K : CochainComplex (ModuleCat ℤ) ℤ`, actual
`T=(ZMod 4)²`, and integer cut `n`,
\[
  \tau_{\ge n}(G_TK)\xrightarrow{\sim}G_T(\tau_{\ge n}K).
\]
Only cokernel preservation is used, so this remains valid for the actual nonflat coefficient.

Source: native tensor colimit preservation and the full incoming-cokernel comparison theorem. -/
lemma isIso_tensorCoefficient_lowerSmart (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (n : ℤ) :
    IsIso (lowerSmartCoefficientMorphism K tensorCoefficient n) :=
  isIso_lowerSmartCoefficientMorphism K tensorCoefficient n

/-- **The actual Hom coefficient has an upper comparison despite failing right exactness.**
For the same original nonsplit Hom coefficient,
\[
  \neg\operatorname{PreservesFiniteColimits}(F_X).
\]
This does not affect its actual full upper comparison, which uses the kernel side.

Source: the original epic projection counterexample and native right-exact functor epicity. -/
lemma homCoefficient_not_preservesFiniteColimits : ¬ PreservesFiniteColimits homCoefficient := by
  intro h
  letI := h
  exact homCoefficient_map_q_not_epi (by infer_instance)

/-- **The actual tensor coefficient has a lower comparison despite failing left exactness.**
For the same actual nonflat modular tensor coefficient,
\[
  \neg\operatorname{PreservesFiniteLimits}(G_T).
\]
Its actual full lower comparison still follows from the different, cokernel hypothesis.

Source: the original monomorphism counterexample and native left-exact functor monicity. -/
lemma tensorCoefficient_not_preservesFiniteLimits : ¬ PreservesFiniteLimits tensorCoefficient := by
  intro h
  letI := h
  exact tensorCoefficient_map_four_not_mono (by infer_instance)

end CategoryTheory.NonsplitCorrectSideTruncationComparisons
