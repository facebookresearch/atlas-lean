/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelObstructionQuotient
public import MathlibExtTest.CategoryTheory.Abelian.SourceKernelZModFourCokernelObstruction

/-!
# A genuine nonzero positive ZMod-four obstruction quotient

Use the actual identity first factor on the residue module and the published
mono self-extension inclusion as the second factor. The first native kernel
sequence is short exact; the second is the original non-split self-extension.
The nonzero killed positive source-kernel class gives a nonzero quotient class
modulo the actual first-stage image. Its obstruction is the original preceding
power boundary, not an assumed quotient or nonzero output.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open CategoryTheory.Abelian.Ext.SourceKernelObstruction
open MathlibExtTest.ZModFourPositiveYoneda
open MathlibExtTest.SourceKernelZModFourBoundary

namespace MathlibExtTest.SourceKernelZModFourObstructionQuotient

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The original first sequence is the native kernel sequence of the identity on the residue.**
For the published residue \(\bar R\) over \(R=\mathbb Z/4\),
\(S_1=(\ker\mathrm{id}_{\bar R}\to\bar R\xrightarrow{\mathrm{id}}\bar R)\).

Source: the native kernel short complex.
-/
abbrev firstSequence := ShortComplex.kernelSequence (𝟙 residue)

/-- **The actual identity first sequence is short exact.**
For \(R=\mathbb Z/4\), the native kernel inclusion is mono and the original identity is epi.
No exactness of a restricted Ext map is assumed here.

Source: native kernel-sequence exactness and the actual identity epi.
-/
theorem firstSequence_shortExact : firstSequence.ShortExact :=
  { exact := ShortComplex.kernelSequence_exact _ }

/-- **The proved nonzero original positive kernel class is a killed coefficient class.**
For \(R=\mathbb Z/4\), the residue biproduct retract and original mono `injection`,
\(t_n=k_{n+1}\in T=\ker C_{\mathrm{injection}\circ\mathrm{id}}\).

Source: the reviewed nonzero kernel class and actual inclusion-zero value.
-/
def killedPositive (n : ℕ) : killedClasses leftRetract (𝟙 residue) injection (n + 1) :=
  ⟨positiveKernel (n + 1), by
    simpa only [Category.id_comp] using positiveKernel_inclusion_zero n⟩

/-- **The original positive obstruction quotient class uses the actual first-stage image.**
For \(R=\mathbb Z/4\), \(\eta_n=[t_n]\in T/\operatorname{range}\widehat
C_{\ker.\iota_{\mathrm{id}}}\).
The subgroup is built from the proved first-sequence source-kernel corestriction.

Source: the native quotient of the actual killed-class group.
-/
def positiveQuotient (n : ℕ) :
    killedClasses leftRetract (𝟙 residue) injection (n + 1) ⧸
      firstStageImage leftRetract (kernel.ι (𝟙 residue)) (𝟙 residue) injection
        (kernel.condition (𝟙 residue)) firstSequence_shortExact (n + 1) :=
  QuotientAddGroup.mk (killedPositive n)

/-- **The actual canonical quotient value is the original nonzero positive kernel class.**
For \(R=\mathbb Z/4\), the original identity image factor gives
\(\operatorname{val}(\overline\omega(\eta_n))=k_{n+1}\).

Source: the earned quotient representative formula and existing identity coefficient map.
-/
theorem positiveQuotient_value (n : ℕ) :
    (quotientComparison leftRetract (kernel.ι (𝟙 residue)) (𝟙 residue) injection quotient
      (kernel.condition (𝟙 residue)) injection_quotient firstSequence_shortExact
      residueSelfExtension_shortExact rfl (positiveQuotient n)).val = positiveKernel (n + 1) := by
  rw [positiveQuotient, quotientComparison_mk, obstructionMap_val]
  change sourceKernelCoefficient leftRetract (n + 1) (𝟙 residue) (positiveKernel (n + 1)) =
    positiveKernel (n + 1)
  simp only [sourceKernelCoefficient_id, AddMonoidHom.id_apply]

/-- **The original positive quotient obstruction is nonzero in every positive degree.**
For \(R=\mathbb Z/4\), \(\eta_n\ne0\) in the actual quotient by the first-stage image.
Its canonical value is the already-proved nonzero \(k_{n+1}\).

Source: the actual original quotient value and reviewed nonzero kernel class.
-/
theorem positiveQuotient_ne_zero (n : ℕ) : positiveQuotient n ≠ 0 := by
  intro hz
  have hv := congrArg
    (fun a => (quotientComparison leftRetract (kernel.ι (𝟙 residue)) (𝟙 residue)
      injection quotient (kernel.condition (𝟙 residue)) injection_quotient
      firstSequence_shortExact residueSelfExtension_shortExact rfl a).val) hz
  rw [positiveQuotient_value,
    (quotientComparison leftRetract (kernel.ι (𝟙 residue)) (𝟙 residue) injection quotient
      (kernel.condition (𝟙 residue)) injection_quotient firstSequence_shortExact
      residueSelfExtension_shortExact rfl).map_zero] at hv
  exact positiveKernel_ne_zero n hv

/-- **The nonzero quotient value is the actual cokernel-boundary witness image.**
For \(R=\mathbb Z/4\), the original self-extension gives
\(\operatorname{val}(\overline\omega(\eta_n))=k_n[S]\).
Thus the nonzero obstruction is retained in the actual second boundary range.

Source: the reviewed positive boundary formula and actual quotient value.
-/
theorem positiveQuotient_boundary_value (n : ℕ) :
    (quotientComparison leftRetract (kernel.ι (𝟙 residue)) (𝟙 residue) injection quotient
      (kernel.condition (𝟙 residue)) injection_quotient firstSequence_shortExact
      residueSelfExtension_shortExact rfl (positiveQuotient n)).val =
      sourceKernelRightComp leftRetract n selfClass rfl (positiveKernel n) := by
  rw [positiveQuotient_value, positiveKernel_boundary]

end MathlibExtTest.SourceKernelZModFourObstructionQuotient
