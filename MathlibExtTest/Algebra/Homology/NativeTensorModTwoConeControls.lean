/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NativeIntegerConeSquareControls
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Actual nonflat tensor coefficients on original integer cone squares

Use the native functor `T = (-) ⊗[ℤ] ZMod 2` on integer modules. Tensor balance
shows that every actual image module is killed by two. The coefficient image
of the original scalar-two cone map, and its native comparison-square map,
are therefore zero. Its original degree-zero homology effect on the four-cone
is nonzero, as detected by the original cyclic observation.

The tensor functor is nonzero and does not preserve monomorphisms: it kills
the original injective doubling map on ℤ while retaining a nonzero pure tensor.
No exactness or original-to-image homology comparison is assumed.

Source: derived here using native tensor balance and the original cone observations.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex CochainComplex.NativeConeSquare

namespace MathlibExtTest.NativeIntegerCone

/-- **The actual nonflat coefficient is the native right tensor functor.**

On the original category `V = ModuleCat.{0} ℤ`, tensor with the actual cyclic
module `Cyclic 2`. Its native monoidal implementation retains the original
module maps; no chosen complex or homology model is part of the data.

Source: the native module tensor functor. -/
abbrev tensorTwo : V ⥤ V := tensorRight (Cyclic 2)

/-- **Tensor balance kills two on each actual coefficient image.**

For an arbitrary original integer module `M` and an actual element of
`T(M) = M ⊗[ℤ] ZMod 2`, transfer scalar two to the cyclic factor. The result
is zero for every pure tensor and hence for every tensor by native induction.

Source: native tensor balance and the actual cyclic scalar equation. -/
theorem tensorTwo_two_smul_zero (M : V) (x : tensorTwo.obj M) : (2 : ℤ) • x = 0 := by
  have hb (b : ZMod 2) : (2 : ℤ) • b = 0 := by
    rw [zsmul_eq_mul]
    norm_num
  change (2 : ℤ) • (x : M ⊗[ℤ] ZMod 2) = 0
  induction x using TensorProduct.inductionOn with
  | tmul m b => rw [← TensorProduct.tmul_smul, hb]; simp
  | add x y hx hy => simp only [smul_add, hx, hy, add_zero]

/-- **Every original scalar-two complex map has actual zero tensor image.**

For any integer cochain complex `K` over `V`, the native mapped-complex
functor sends `2 • 𝟙 K` to zero. Each actual component is zero by the preceding
tensor-balance equation. This is a statement about the mapped map, not about
preservation of original homology.

Source: native additive mapped-complex functor and actual tensor torsion. -/
theorem tensorTwo_complex_scalar_zero (K : CochainComplex V ℤ) :
    (tensorTwo.mapHomologicalComplex (.up ℤ)).map ((2 : ℤ) • 𝟙 K) = 0 := by
  rw [Functor.map_zsmul, Functor.map_id]
  ext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • x = 0
  exact tensorTwo_two_smul_zero (K.X q) x

/-- **The original scalar-two integer cone map has actual zero tensor image.**

For every original modulus `n`, apply `T_*` to the actual `scalarConeMap n 2`.
Its structural scalar identity law and actual tensor torsion prove it is zero.
The original integer cone and its degree-zero observation remain unchanged.

Source: the original scalar cone law and actual coefficient annihilation. -/
theorem tensorTwo_original_scalar_zero (n : ℕ) :
    (tensorTwo.mapHomologicalComplex (.up ℤ)).map (scalarConeMap n 2) = 0 := by
  rw [scalarConeMap_eq]
  exact tensorTwo_complex_scalar_zero (Cone n)

private theorem scalar_two_square (n : ℕ) :
    comparison n ≫ S.map ((2 : ℤ) • 𝟙 Z) =
      S.map ((2 : ℤ) • 𝟙 Z) ≫ comparison n := by
  simp only [Functor.map_zsmul, Functor.map_id, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

/-- **The actual native cone map of the tensor-image scalar square is zero.**

For `n`, the original scalar-two endpoint square induces its native cone map
after applying `T_*`. The proved coefficient source square conjugates this
map to the actual zero tensor image of `scalarConeMap n 2`; cancellation of
the existing native comparison Iso proves zero without an outcome-Iso input.

Source: the general coefficient source square and actual tensor annihilation. -/
theorem tensorTwo_native_scalar_square_zero (n : ℕ) :
    let T := tensorTwo.mapHomologicalComplex (.up ℤ)
    mappingCone.map (T.map (comparison n)) (T.map (comparison n))
      (T.map (S.map ((2 : ℤ) • 𝟙 Z))) (T.map (S.map ((2 : ℤ) • 𝟙 Z)))
      (by rw [← T.map_comp, scalar_two_square, T.map_comp]) = 0 := by
  let T := tensorTwo.mapHomologicalComplex (.up ℤ)
  apply (cancel_epi (mappingCone.mapHomologicalComplexIso (comparison n) tensorTwo).hom).1
  rw [← coefficient_source_square tensorTwo (comparison n) (comparison n)
    (S.map ((2 : ℤ) • 𝟙 Z)) (S.map ((2 : ℤ) • 𝟙 Z)) (scalar_two_square n)]
  change T.map (scalarConeMap n 2) ≫ _ = _
  rw [tensorTwo_original_scalar_zero, zero_comp, comp_zero]

/-- **The original nonzero four-cone homology effect is killed by the actual nonflat coefficient.**

For the original cone of multiplication by four on the single integer complex,
the scalar-two map has nonzero native degree-zero homology. Its actual image
under `T_*` has zero degree-zero homology because that image map is zero.
No comparison between `T(H⁰ K)` and `H⁰(T_*K)` is used.

Source: the original cyclic observation and actual coefficient-map annihilation. -/
theorem original_four_nonzero_tensor_homology_zero :
    H.map (scalarConeMap 4 2) ≠ 0 ∧
      H.map ((tensorTwo.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 2)) = 0 := by
  refine ⟨scalar_four_homology_ne_zero, ?_⟩
  rw [tensorTwo_original_scalar_zero, Functor.map_zero]

/-- **The actual tensor coefficient contains its original unit tensor.**

In `T(Z) = ℤ ⊗[ℤ] ZMod 2`, use the native pure tensor `1 ⊗ 1`.
The element retains the original integer and cyclic factors; its nonzero
value is earned by the following native unitor readout.

Source: the original native pure tensor. -/
def tensorTwo_unit : tensorTwo.obj Z := (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)

/-- **The actual coefficient functor retains a nonzero original pure tensor.**

In `T(Z) = ℤ ⊗[ℤ] ZMod 2`, the pure tensor `1 ⊗ 1` is nonzero. The native
left unitor reads it as one in `ZMod 2`, so the coefficient is not a zero
functor and its scalar-map failure has a genuine nonzero carrier.

Source: the native tensor left unitor on the original pure tensor. -/
theorem tensorTwo_unit_ne_zero : tensorTwo_unit ≠ 0 := by
  intro h
  have hh := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
  have h1 : (1 : ZMod 2) = 0 := by
    simpa only [tensorTwo_unit, TensorProduct.lid_tmul, one_smul, map_zero] using hh
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) h1

private theorem integer_double_mono : Mono ((2 : ℤ) • 𝟙 Z) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  omega

/-- **Tensoring fails monicity on the actual original injective doubling map.**

The original integer map `2 • 𝟙 Z` is monic. Its actual tensor image is zero,
and the original nonzero pure tensor is sent to the same value as zero. Thus
this image is not monic; no abstract nonflatness outcome is supplied as data.

Source: actual tensor torsion and the original pure-tensor witness. -/
theorem tensorTwo_double_not_mono : ¬ Mono (tensorTwo.map ((2 : ℤ) • 𝟙 Z)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).1 h
  have hz : tensorTwo.map ((2 : ℤ) • 𝟙 Z) = 0 := by
    rw [Functor.map_zsmul, Functor.map_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ℤ) • x = 0
    exact tensorTwo_two_smul_zero Z x
  apply tensorTwo_unit_ne_zero
  apply hi
  rw [hz]
  rfl

/-- **The actual coefficient functor does not preserve monomorphisms.**

Use the same native `T : V ⥤ V` and original monic doubling map on ℤ. Its
proved nonmonic image contradicts preservation of monomorphisms, with no
global exactness or replacement assertion involved.

Source: the original injective map and actual coefficient-image failure. -/
theorem tensorTwo_not_preservesMonomorphisms : ¬ tensorTwo.PreservesMonomorphisms := by
  intro h
  letI := h
  letI := integer_double_mono
  exact tensorTwo_double_not_mono inferInstance

/-- **The actual cyclic coefficient module is not flat over the original integers.**

The original regular integer scalar two acts as zero on `ZMod 2`, but sends
the distinct elements one and zero to the same value. Native flat-module
regular-scalar injectivity therefore contradicts flatness. This uses the
actual module, without a Field or flatness premise on the coefficient.

Source: native flat-module regular-scalar injectivity and the original cyclic values. -/
theorem tensorTwo_module_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  letI := h
  have hr : IsRegular (2 : ℤ) := by
    constructor <;> intro x y hx <;> omega
  have hi : IsSMulRegular (ZMod 2) (2 : ℤ) := Module.Flat.isSMulRegular_of_isRegular hr
  have hvalues : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by decide
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (hi hvalues)

end MathlibExtTest.NativeIntegerCone
