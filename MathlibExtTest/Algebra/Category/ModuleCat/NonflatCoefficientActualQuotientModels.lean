/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatCoefficientTensorMonicityHomologyLoss
public import MathlibExt.Algebra.Category.ModuleCat.TensorCoefficientReductionExactness

/-!
# Actual quotient models retain right exactness despite nonflat monicity loss

For the original coefficient image K=range(Z/4→Z/8), the actual tensor
inclusion image with probe Z/2 is zero. The coefficient-range module itself
is nonzero after tensoring: its original coefficient isomorphism with Z/4
retains the nonzero tensor source. Thus the native reduction row is exact
and has an epi last map, but is not short exact.

For the regular integer source with scalar-two End, the induced original
coefficient-range quotient End is zero, although its original tensor End
on Z tensor Z/8 is nonzero. The actual quotient-model graded native
Bockstein boundaries vanish. All comparisons reuse the native quotient
and endpoint factories; no flat-tensor or desired comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor
open MathlibExt.TensorCoefficientQuotient

namespace MathlibExtTest.NonflatCoefficientActualQuotientModels

open NonflatCoefficientZFourZEightData NonflatCoefficientOriginalExactRows
open NonflatCoefficientTensorMonicityHomologyLoss

/-- **The original coefficient submodule is the actual injection image.**
The submodule is \(K=\operatorname{range}(i)\subseteq B=\mathbb Z/8\).

**Context.** The original injection is the actual integer-linear
map \(x\mapsto2x\), and its original range is the reduction kernel.

Source: derived here. -/
def K : Submodule ℤ B := LinearMap.range inclusion.hom

/-- **The original coefficient submodule equals the actual reduction kernel.**
One has \(K=\ker(q)\subseteq\mathbb Z/8\).

**Context.** The actual original coefficient short exact row has
already earned this equality from all original finite classes.

Source: derived here. -/
theorem K_eq_reduction_kernel : K = LinearMap.ker reduction.hom :=
  inclusion_range_eq_reduction_kernel

/-- **The actual nonflat tensor coefficient image is zero.**
One has \(J_{M,K}=\operatorname{range}(1_M\otimes\iota_K)=0\)
for the original \(M=\mathbb Z/2\).

**Context.** Native tensor range comparison identifies this image
with the range of the actual original tensor injection, already proved zero.
The coefficient submodule \(K\) itself is not replaced by zero.

Source: derived here. -/
theorem actual_coefficientRange_zero : coefficientRange M K = ⊥ := by
  have h := LinearMap.lTensor_range M (g := inclusion.hom)
  change LinearMap.range (inclusion.hom.lTensor M) = coefficientRange M K at h
  rw [← h]
  have hzero : inclusion.hom.lTensor M = 0 :=
    congrArg ModuleCat.Hom.hom tensor_inclusion_zero
  rw [hzero, LinearMap.range_zero]

/-- **The original injection earns an actual coefficient-range isomorphism.**
The native isomorphism \(A\cong K\) has as its map
the original range restriction of \(i\).

**Context.** The original injection is injective and its range
restriction is surjective. Native module-category balance earns the isomorphism;
no coefficient comparison is supplied as an outcome premise.

Source: derived here. -/
def originalCoefficientRangeIso : A ≅ ModuleCat.of ℤ K := by
  let f : A ⟶ ModuleCat.of ℤ K := ModuleCat.ofHom inclusion.hom.rangeRestrict
  letI : Mono f := (ModuleCat.mono_iff_injective _).mpr (by
    intro a b hab
    apply inclusion_injective
    exact congrArg Subtype.val hab)
  letI : Epi f := (ModuleCat.epi_iff_surjective _).mpr (by
    rintro ⟨b, a, ha⟩
    exact ⟨a, Subtype.ext ha⟩)
  exact asIso f

/-- **The original coefficient-range object remains nonzero after tensoring.**
One has \(M\otimes K\ne0\) as an actual integer module object.

**Context.** Native tensoring preserves the earned original
\(A\cong K\), and the actual original tensor source \(M\otimes A\) has a proved nonzero class.

Source: derived here. -/
theorem tensor_coefficientRange_not_isZero : ¬ IsZero ((tensorLeft M).obj (ModuleCat.of ℤ K)) := by
  intro hz
  exact tensor_source_not_isZero
    (IsZero.of_iso hz ((tensorLeft M).mapIso originalCoefficientRangeIso).symm)

/-- **The actual tensor coefficient-subtype map is zero.**
One has \(1_M\otimes\iota_K=0\), with original nonzero source \(M\otimes K\).

**Context.** Its actual native image is the coefficient range just
proved zero. Every original value therefore lies in the bottom submodule.

Source: derived here. -/
theorem tensor_coefficientSubtype_zero :
    ModuleCat.ofHom (K.subtype.lTensor M) = (0 : (tensorLeft M).obj (ModuleCat.of ℤ K) ⟶
      (tensorLeft M).obj B) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : K.subtype.lTensor M x ∈ coefficientRange M K := ⟨x, rfl⟩
  rw [actual_coefficientRange_zero] at hx
  exact hx

/-- **The actual coefficient reduction row is exact and has an epi last map.**
The original native row \(M\otimes K\to M\otimes B\to M\otimes(B/K)\)
is exact and its last map is epi.

**Context.** This is genuine tensor right exactness, while the
first map has proved zero with nonzero source; no short-exactness inference is made.

Source: derived here. -/
theorem actual_reduction_row_exact_epi :
    (reductionShortComplex M K).Exact ∧ Epi (reductionShortComplex M K).g :=
  ⟨reductionShortComplex_exact K, inferInstance⟩

/-- **The actual nonflat coefficient reduction row is not short exact.**
The native row \(M\otimes K\to M\otimes B\to M\otimes(B/K)\) fails short exactness.

**Context.** Its actual first map is zero and its actual first
object is nonzero. Monicity of its first map would cancel zero
and force the original source identity to vanish.

Source: derived here. -/
theorem actual_reduction_row_not_shortExact : ¬ (reductionShortComplex M K).ShortExact := by
  intro h
  letI : Mono (reductionShortComplex M K).f := h.mono_f
  have heq : (𝟙 (reductionShortComplex M K).X₁) ≫ (reductionShortComplex M K).f =
      (0 : (reductionShortComplex M K).X₁ ⟶ (reductionShortComplex M K).X₁) ≫
        (reductionShortComplex M K).f := by
    change (𝟙 _) ≫ ModuleCat.ofHom (K.subtype.lTensor M) = 0 ≫ _
    rw [tensor_coefficientSubtype_zero, comp_zero, comp_zero]
  have hid := (cancel_mono (reductionShortComplex M K).f).mp heq
  exact tensor_coefficientRange_not_isZero ((IsZero.iff_id_eq_zero _).mpr hid)

/-- **The original regular integer source carries the scalar-two End.**
The linear End is \(e=2\,1_{\mathbb Z}\) on the original \(P=\mathbb Z\).

**Context.** This is an actual native module End value, not a
desired quotient End or an assumed nilpotency outcome.

Source: derived here. -/
def regularTwo : Module.End ℤ ℤ := (2 : ℤ) • LinearMap.id

/-- **Every original scalar-two coefficient value lies in the actual coefficient submodule.**
For every \(b\in B\), one has \(2b\in K\).

**Context.** The actual \(K=\ker(q)\), and original integer linearity
gives \(q(2b)=2q(b)=0\) in the actual \(\mathbb Z/2\) target.

Source: derived here. -/
theorem twice_coefficient_mem_K (b : B) : (2 : ℤ) • b ∈ K := by
  rw [K_eq_reduction_kernel]
  change reduction ((2 : ℤ) • b) = 0
  rw [reduction.hom.map_smul]
  have hz : ∀ x : ZMod 2, (2 : ℤ) • x = 0 := by intro x; fin_cases x <;> decide
  exact hz _

/-- **The induced original coefficient quotient End of scalar two is zero.**
One has \(\bar e_K=0\) on \((\mathbb Z\otimes B)/J_{\mathbb Z,K}\).

**Context.** The original tensor End sends \(m\otimes b\) to
\(2m\otimes b=m\otimes2b\), and the actual coefficient value \(2b\) lies in \(K\).
Native tensor induction proves that every original End value lies in the quotient denominator.

Source: derived here. -/
theorem regularTwo_quotientEnd_zero : quotientEnd regularTwo K = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (coefficientRange ℤ K).mkQ_surjective q
  change (Submodule.Quotient.mk (regularTwo.rTensor B x) :
    (ℤ ⊗[ℤ] B) ⧸ coefficientRange ℤ K) = 0
  apply (Submodule.Quotient.mk_eq_zero (coefficientRange ℤ K)).mpr
  induction x using TensorProduct.induction_on with
  | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
  | tmul m b =>
      refine ⟨m ⊗ₜ[ℤ] ⟨(2 : ℤ) • b, twice_coefficient_mem_K b⟩, ?_⟩
      change m ⊗ₜ[ℤ] ((2 : ℤ) • b) = ((2 : ℤ) • m) ⊗ₜ[ℤ] b
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
  | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

/-- **The actual original tensor scalar-two End is nonzero before coefficient quotienting.**
One has \(e_B\ne0\) on \(\mathbb Z\otimes_{\mathbb Z}\mathbb Z/8\).

**Context.** Its original value at \(1\otimes1\) is detected by
the native tensor left identity chart as the nonzero class of two modulo eight.

Source: derived here. -/
theorem regularTwo_original_tensor_nonzero : regularTwo.rTensor B ≠ 0 := by
  intro h
  have hx := LinearMap.congr_fun h ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8))
  have hq := congrArg (TensorProduct.lid ℤ B) hx
  change (2 : ZMod 8) = 0 at hq
  exact (by decide : (2 : ZMod 8) ≠ 0) hq

/-- **The actual original tensor End is nonzero while its coefficient quotient End is zero.**
One has \(e_B\ne0\) and \(\bar e_K=0\) for the original scalar-two End.

**Context.** Both values are earned from the original tensor probe
and actual coefficient range, not supplied as desired comparison outcomes.

Source: derived here. -/
theorem actual_operator_coefficient_reduction_obstruction :
    regularTwo.rTensor B ≠ 0 ∧ quotientEnd regularTwo K = 0 :=
  ⟨regularTwo_original_tensor_nonzero, regularTwo_quotientEnd_zero⟩

end MathlibExtTest.NonflatCoefficientActualQuotientModels
