/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.ZModEightThirdEquationAndDiagonalData
public import MathlibExtTest.Algebra.Homology.ZModEightJointKernelCokernelControls
public import MathlibExt.Algebra.Homology.IteratedThirdKernelPermutationCoherence
public import MathlibExt.Algebra.Homology.IteratedThirdKernelProductGrouping
public import MathlibExt.Algebra.Homology.IteratedThirdCokernelCoproductGrouping

/-!
# Genuine third Z8 kernel and image constraints retain original nonzero values

The new third equation reduces the original two-dimensional common
two-torsion kernel to its diagonal. The added diagonal image kills an
original nonzero pair-quotient class, but the triple quotient still has a
detected nonzero first-coordinate class. All maps are actual native
inclusions/projections, and the original nonidentity coefficient kills
both retained triple values. Native grouping and braid routes keep them.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ZModEightThirdJointEquations

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.ZModEightJointEquations

/-- The original diagonal four vector earns an element of the actual third joint kernel. -/
def tripleFour : iteratedThirdKernel b c slope :=
  (iteratedThirdModuleKernelIso b c slope).inv ⟨kdiag, kdiag_values.2⟩

/-- The actual total third-kernel inclusion reads the original diagonal four vector. -/
theorem tripleFour_value : iteratedThirdKernelι b c slope tripleFour = kdiag :=
  congrArg (fun f : ModuleCat.of R ((b.hom.ker ⊓ c.hom.ker) ⊓ slope.hom.ker) ⟶ U =>
    f ⟨kdiag, kdiag_values.2⟩) (iteratedThirdModuleKernelIso_inv_ι b c slope)

/-- The original third joint-kernel element is genuinely nonzero. -/
theorem tripleFour_nonzero : tripleFour ≠ 0 := by
  intro h
  have hv := congrArg (iteratedThirdKernelι b c slope) h
  rw [tripleFour_value, map_zero] at hv
  exact kdiag_values.1 hv

/-- The third equation is substantive: the old pair-kernel four-vector has no third lift. -/
theorem old_pair_four_has_no_third_lift :
    ¬ ∃ q : iteratedThirdKernel b c slope,
      kernel.ι (jointKernelι b c ≫ slope) q = kernelFour := by
  rintro ⟨q, hq⟩
  have hi := congrArg (jointKernelι b c) hq
  change iteratedThirdKernelι b c slope q = jointKernelι b c kernelFour at hi
  rw [kernelFour_value] at hi
  have hz := congrArg (fun f : iteratedThirdKernel b c slope ⟶ ModuleCat.of R R => f q)
    (iteratedThirdKernelι_third b c slope)
  change slope (iteratedThirdKernelι b c slope q) = 0 at hz
  rw [hi] at hz
  exact old_pair_vector_not_third hz

/-- The original scalar-two coefficient kills the retained nonzero triple-kernel vector. -/
theorem tripleKernel_coefficient_kills_four :
    iteratedThirdKernelMap b c slope b c slope u u u t
      coefficient_squares.1 coefficient_squares.2 slope_coefficient_square tripleFour = 0 := by
  have hi := (ModuleCat.mono_iff_injective (iteratedThirdKernelι b c slope)).mp inferInstance
  apply hi
  have h := congrArg (fun f : iteratedThirdKernel b c slope ⟶ U => f tripleFour)
    (iteratedThirdKernelMap_ι b c slope b c slope u u u t
      coefficient_squares.1 coefficient_squares.2 slope_coefficient_square)
  change iteratedThirdKernelι b c slope
    (iteratedThirdKernelMap b c slope b c slope u u u t
      coefficient_squares.1 coefficient_squares.2 slope_coefficient_square tripleFour) =
      u (iteratedThirdKernelι b c slope tripleFour) at h
  rw [tripleFour_value, u_kdiag_zero] at h
  simpa only [map_zero] using h

/-- The actual original first-coordinate vector gives a triple-cokernel class. -/
def tripleE0 : iteratedThirdCokernel b c diagonal := iteratedThirdCokernelπ b c diagonal e0

/-- The original three-image detector earns its actual third-cokernel descent. -/
def tripleDetector : iteratedThirdCokernel b c diagonal ⟶ ModuleCat.of R R :=
  iteratedThirdCokernelDesc b c diagonal thirdDetector thirdDetector_annihilates.1
    thirdDetector_annihilates.2.1 thirdDetector_annihilates.2.2

/-- The actual third-cokernel class keeps its original nonzero detector value four. -/
theorem tripleDetector_value : tripleDetector tripleE0 = 4 :=
  (congrArg (fun f : U ⟶ ModuleCat.of R R => f e0)
    (iteratedThirdCokernelπ_desc b c diagonal thirdDetector thirdDetector_annihilates.1
      thirdDetector_annihilates.2.1 thirdDetector_annihilates.2.2)).trans thirdDetector_e0

/-- The original triple-cokernel class is nonzero in its actual native object. -/
theorem tripleE0_nonzero : tripleE0 ≠ 0 := by
  intro h
  have hv := congrArg tripleDetector h
  rw [tripleDetector_value, map_zero] at hv
  exact (by decide : (4 : R) ≠ 0) hv

/-- The original diagonal unit has a class in the native first-pair joint cokernel. -/
def pairDiagonalOne : jointCokernel b c := jointCokernelπ b c (diagonal (1 : R))

/-- The original diagonal unit class is nonzero before the third image is imposed. -/
theorem pairDiagonalOne_nonzero : pairDiagonalOne ≠ 0 := by
  intro h
  have hc := congrArg (fun f : U ⟶ ModuleCat.of R R => f (diagonal (1 : R)))
    (jointCokernelπ_desc b c detector detector_annihilates.1 detector_annihilates.2)
  have hv : quotientDetector pairDiagonalOne = (4 : R) :=
    hc.trans (by decide : detector (diagonal (1 : R)) = 4)
  have hz := congrArg quotientDetector h
  rw [hv, map_zero] at hz
  exact (by decide : (4 : R) ≠ 0) hz

/-- The added original diagonal image kills that retained nonzero first-pair class. -/
theorem third_projection_kills_pair_diagonal :
    cokernel.π (diagonal ≫ jointCokernelπ b c) pairDiagonalOne = 0 :=
  congrArg (fun f : ModuleCat.of R R ⟶ iteratedThirdCokernel b c diagonal => f (1 : R))
    (cokernel.condition (diagonal ≫ jointCokernelπ b c))

/-- The actual first-pair to third-cokernel projection is not monic. -/
theorem third_projection_not_mono : ¬ Mono (cokernel.π (diagonal ≫ jointCokernelπ b c)) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (cokernel.π (diagonal ≫ jointCokernelπ b c))).mp h
  exact pairDiagonalOne_nonzero
    (hi (third_projection_kills_pair_diagonal.trans (map_zero _).symm))

/-- The same original nonidentity coefficient kills the retained triple-cokernel class. -/
theorem tripleCokernel_coefficient_kills_class :
    iteratedThirdCokernelMap b c diagonal b c diagonal u u u t
      coefficient_squares.1 coefficient_squares.2 diagonal_coefficient_square tripleE0 = 0 := by
  have h := congrArg (fun f : U ⟶ iteratedThirdCokernel b c diagonal => f e0)
    (iteratedThirdCokernelπ_map b c diagonal b c diagonal u u u t
      coefficient_squares.1 coefficient_squares.2 diagonal_coefficient_square)
  change iteratedThirdCokernelMap b c diagonal b c diagonal u u u t
      coefficient_squares.1 coefficient_squares.2 diagonal_coefficient_square tripleE0 =
    iteratedThirdCokernelπ b c diagonal (u e0) at h
  have hu : u e0 = b (![0, 1] : V) := by decide
  rw [hu] at h
  exact h.trans (congrArg (fun f : U ⟶ iteratedThirdCokernel b c diagonal =>
    f (![0, 1] : V)) (first_iteratedThirdCokernelπ b c diagonal))

/-- Both actual adjacent-swap braid routes agree on the retained nonzero triple vector. -/
theorem tripleFour_braid_routes :
    (iteratedThirdKernelSwapFirst b c slope ≫ iteratedThirdKernelSwapLast c b slope ≫
      iteratedThirdKernelSwapFirst c slope b) tripleFour =
    (iteratedThirdKernelSwapLast b c slope ≫ iteratedThirdKernelSwapFirst b slope c ≫
      iteratedThirdKernelSwapLast slope b c) tripleFour :=
  congrArg (fun f : iteratedThirdKernel b c slope ⟶ iteratedThirdKernel slope c b =>
    f tripleFour) (iteratedThirdKernelSwap_braid b c slope)

/-- The actual native pullback grouping retains the original triple-kernel coordinate. -/
theorem tripleFour_pullback_value :
    kernelPullbackι (prod.lift b c) slope
      ((iteratedThirdKernelPullbackIso b c slope).hom tripleFour) = kdiag :=
  (congrArg (fun f : iteratedThirdKernel b c slope ⟶ U => f tripleFour)
    (iteratedThirdKernelPullbackIso_ι b c slope)).trans tripleFour_value

end MathlibExtTest.ZModEightThirdJointEquations
