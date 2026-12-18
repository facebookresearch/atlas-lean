/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatTensorBocksteinNonsplit

/-!
# A nonzero nonsplit boundary killed by actual nonflat coefficient reduction

The actual reduction Z/8 → Z/2 induces the native tensor Hom operator
square and the intrinsic graded sequence map. The second actual tensor End
value is zero, so every original target native and coordinate Bockstein
vanishes. Native snake naturality therefore makes the original nonzero
first boundary zero after the actual coefficient cokernel map.

Both coefficients are nonflat, the original reduction map is nonzero,
and the source intrinsic layer is genuinely nonsplit. The example concerns
the actual intrinsic operators and their maps, without a false assertion
that tensoring preserves an earlier kernel, exact row or splitting.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor
open MathlibExt.EndHom MathlibExt.EndHomLayerBockstein
open MathlibExt.EndHomTensorCoefficient

namespace MathlibExtTest.NonflatTensorBocksteinReduction

open NonflatZ8LayerBocksteinData NonflatTensorBocksteinCoefficients
open NonflatTensorBocksteinNonsplit

/-- **All actual target tensor Bockstein boundaries vanish after reduction to Z/2.**
For every \(n\in\mathbb N\), \(z\in\mathbb Z\), one has
\(\delta_{U,e_2,n,z}=0\).

**Context.** The actual tensor End \(e_2\) is zero, so its original
first power is zero. The published nilpotent bound kills the actual
right range and native scalar-kernel source in every layer.

Source: derived here. -/
theorem target_native_boundaries_zero (n : ℕ) (z : ℤ) :
    nativeConnecting U (tensorTargetEnd V2 regularPrimary) n z = 0 :=
  nativeConnecting_zero_of_nilpotent_bound _ 1 n z
    (by simpa only [pow_one] using second_tensor_primary_zero) (Nat.succ_le_succ (Nat.zero_le n))

/-- **The actual target coordinate boundaries vanish in the same full range.**
For every \(n,z\), one has \(\partial_{U,e_2,n,z}=0\)
in the original module-kernel and range-quotient charts.

**Context.** The published native/coordinate zero equivalence uses
the actual two original charts and the proved target native boundary zero.

Source: derived here. -/
theorem target_coordinate_boundaries_zero (n : ℕ) (z : ℤ) :
    connectingCoordinates U (tensorTargetEnd V2 regularPrimary) n z = 0 :=
  (connectingCoordinates_zero_iff _ n z).mpr (target_native_boundaries_zero n z)

/-- **Actual coefficient cokernel transport kills each original source native boundary.**
With \(C_u\) the left native cokernel component, one has
\(\delta_{U,e_8,n,z}\gg C_u=0\) for every original layer and scalar.

**Context.** The actual coefficient snake map is constructed from
native kernel/cokernel maps. Its target boundary is proved zero, so
the original native snake naturality equation gives this conclusion.

Source: derived here. -/
theorem source_native_boundary_killed_by_reduction (n : ℕ) (z : ℤ) :
    nativeConnecting U (tensorTargetEnd V regularPrimary) n z ≫
      (tensorBocksteinSnakeMap (X := U) regularPrimary reduction n z).f₃.τ₁ = 0 := by
  rw [nativeBockstein_tensorCoefficient_naturality, target_native_boundaries_zero, comp_zero]

/-- **The actual coordinate quotient transport kills the same source boundary.**
With \(c_u\) the original left quotient coefficient map, one has
\(\partial_{U,e_8,n,z}\gg c_u=0\) for every \(n,z\).

**Context.** Native naturality is retained under both original charts;
the target coordinate boundary is proved zero, without a desired comparison premise.

Source: derived here. -/
theorem source_coordinate_boundary_killed_by_reduction (n : ℕ) (z : ℤ) :
    connectingCoordinates U (tensorTargetEnd V regularPrimary) n z ≫
      tensorLeftCokernelCoordinateMap (X := U) regularPrimary reduction n z = 0 := by
  rw [coordinateBockstein_tensorCoefficient_naturality,
    target_coordinate_boundaries_zero, comp_zero]

/-- **A genuine nonzero nonsplit source boundary is annihilated by actual coefficient transport.**
The scalar-two first boundary is nonzero, but its composite with
the actual left coefficient cokernel map for \(u:N_8\to N_2\) is zero.

**Context.** Both coefficient modules are genuinely nonflat; the map
\(u\) itself is nonzero. The zero composite follows from the original
target End action and native snake square, not from an exact-tensor premise.

Source: derived here. -/
theorem nonzero_boundary_annihilated_by_actual_reduction :
    nativeConnecting U (tensorTargetEnd V regularPrimary) 0 (2 : ℤ) ≠ 0 ∧
      nativeConnecting U (tensorTargetEnd V regularPrimary) 0 (2 : ℤ) ≫
        (tensorBocksteinSnakeMap (X := U) regularPrimary reduction 0 (2 : ℤ)).f₃.τ₁ = 0 :=
  ⟨first_intrinsic_native_boundary_nonzero, source_native_boundary_killed_by_reduction 0 2⟩

/-- **Both original intrinsic coefficient rows remain short exact.**
The \(N_8\) and \(N_2\) kernel-layer rows are actually short exact
in every original power layer \(n\).

**Context.** Each row is the intrinsic native End-Hom sequence of
its own actual tensor operator; no tensoring of an earlier row is invoked.

Source: derived here. -/
theorem both_intrinsic_tensor_rows_shortExact (n : ℕ) :
    (kernelLayerRangeSequence U (tensorTargetEnd V regularPrimary) n).ShortExact ∧
      (kernelLayerRangeSequence U (tensorTargetEnd V2 regularPrimary) n).ShortExact :=
  ⟨kernelLayerRangeSequence_shortExact _ _, kernelLayerRangeSequence_shortExact _ _⟩

end MathlibExtTest.NonflatTensorBocksteinReduction
