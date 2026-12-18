/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatZ8LayerBocksteinSecondBoundary
public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryScalarMultiples

/-!
# Actual scalar-four comparison in the original ℤ/8 layer boundary

The original first power layer and its nonflat integer coefficients are
retained. Scalar four kills the right value two, and its original middle
lift one has scalar image the original left value four. The actual native
coordinate boundary at scalar four is therefore nonzero on that new input.

It vanishes on the old right value four, whose middle lift two has zero
scalar-four image. This records genuine scalar-kernel growth and actual
boundary behavior; it does not identify scalar-two and scalar-four kernels
or prescribe the connecting-map value as a premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom MathlibExt.EndHomLayerBockstein
open MathlibExtTest.NonflatZ8LayerBocksteinData
open MathlibExtTest.NonflatZ8LayerBocksteinFirstBoundary

namespace MathlibExtTest.NonflatZ8LayerBocksteinScalarFour

/-- **Actual scalar four kills every original left first-layer element.**
The original left scalar-four endomorphism is zero, since the actual
scalar-two endomorphism of that layer is already zero.

**Context.** Canonical integer scalar associativity supplies the
calculation; no quotient-zero or annihilation outcome is assumed.

Source: derived here. -/
theorem leftScalarFour_zero (a : (kernelLayerRangeSequence U primary 0).X₁) :
    (layerScalarEndomorphism U primary 0 (4 : ℤ)).τ₁ a = 0 := by
  have hz : (2 : ℤ) • a = 0 := leftScalarTwo_zero 0 a
  change (4 : ℤ) • a = 0
  calc
    (4 : ℤ) • a = (2 : ℤ) • ((2 : ℤ) • a) := (smul_smul (2 : ℤ) (2 : ℤ) a).symm
    _ = 0 := by rw [hz, smul_zero]

/-- **The original two probe is killed by actual scalar four.**
The equation is \(4h_2=0\), using the original integer Hom action.

Source: derived here. -/
theorem quadruple_probe_two_zero : (4 : ℤ) • probe 2 = 0 := by
  rw [probe_zsmul, show (4 : ℤ) • (2 : A) = 0 by decide]
  all_goals
    apply ModuleCat.hom_ext
    exact LinearMap.toSpanSingleton_zero ℤ A

/-- **The actual scalar-four right kernel contains the original right two value.**
The element \(y_4=h_2\in I_1\) has original primary witness \(h_1\)
and is killed by the actual right scalar-four endomorphism.

Source: derived here. -/
def rightTwoFour : (layerScalarEndomorphism U primary 0 (4 : ℤ)).τ₃.hom.ker :=
  ⟨⟨probe 2, probe 1, by simpa only [pow_one] using primary_probe_values.1⟩, by
    apply Subtype.ext
    exact quadruple_probe_two_zero⟩

/-- **The actual original middle lift is the regular one probe.**
The value \(m_4=h_1\) lies in the original identity range \(I_0\).

Source: derived here. -/
def middleOne : (kernelLayerRangeSequence U primary 0).X₂ :=
  ⟨probe 1, probe 1, by simp only [pow_zero, postOperator_one, LinearMap.id_apply]⟩

/-- **The original middle lift maps to the actual new scalar-four kernel value.**
The equation is \(g_0(m_4)=y_4\).

Source: derived here. -/
theorem middleOne_maps_rightTwoFour :
    (kernelLayerRangeSequence U primary 0).g middleOne = (rightTwoFour : _) := by
  apply Subtype.ext
  exact primary_probe_values.1

/-- **The original left value four maps to the actual scalar-four middle image.**
The equation is \(f_0(a_0)=4m_4\), retaining the original left value and operator.

Source: derived here. -/
theorem leftFour_maps_quadruple_middleOne :
    (kernelLayerRangeSequence U primary 0).f leftFour =
      (layerScalarEndomorphism U primary 0 (4 : ℤ)).τ₂ middleOne := by
  apply Subtype.ext
  change postOperator U (primary ^ 0) (probe 4) = (4 : ℤ) • probe 1
  rw [pow_zero, postOperator_one, LinearMap.id_apply, probe_zsmul] <;>
    exact congrArg probe (by decide : (4 : A) = (4 : ℤ) • (1 : A))

/-- **The actual scalar-four boundary has the original nonzero left quotient value.**
The equation is \(\partial_{0,4}(y_4)=[a_0]\).

**Context.** The two actual original lift equations have been proved;
the native coordinate connecting-map reader derives the boundary value.

Source: derived here. -/
theorem scalarFour_boundary_value :
    connectingCoordinates U primary 0 (4 : ℤ) rightTwoFour = Submodule.Quotient.mk leftFour :=
  connectingCoordinates_apply_of_lift primary 0 4 rightTwoFour middleOne leftFour
    middleOne_maps_rightTwoFour leftFour_maps_quadruple_middleOne

/-- **The actual original scalar-four connecting map is nonzero.**
The original right value two maps to the nonzero class of \(a_0\)
in the actual left scalar-four quotient.

**Context.** Every actual left scalar-four image is zero, so a
hypothetical zero quotient class would contradict the original left value's nonzero proof.

Source: derived here. -/
theorem scalarFour_coordinate_boundary_nonzero :
    connectingCoordinates U primary 0 (4 : ℤ) ≠ 0 := by
  intro h
  have hy := congrArg (fun f => f rightTwoFour) h
  have hq := scalarFour_boundary_value.symm.trans hy
  rcases Submodule.Quotient.mk_eq_zero.mp hq with ⟨a, ha⟩
  exact leftFour_nonzero (ha.symm.trans (leftScalarFour_zero a))

/-- **The new scalar-four right value is not killed by the old scalar two.**
The actual right element \(h_2\in I_1\) has secondary double \(h_4\ne0\).

**Context.** This is an original Hom-value calculation; it does not
claim equal scalar-two and scalar-four kernel objects.

Source: derived here. -/
theorem rightTwoFour_not_scalarTwo_zero :
    (layerScalarEndomorphism U primary 0 (2 : ℤ)).τ₃ (rightTwoFour : _) ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  change (2 : ℤ) • probe 2 = 0 at hv
  have hp : (2 : ℤ) • probe 2 = probe 4 :=
    (post_primary (probe 2)).symm.trans primary_probe_values.2.1
  exact probe_four_nonzero (hp.symm.trans hv)

/-- **The actual scalar-four kernel also retains the original old right value four.**
The value \(h_4\in I_1\) is killed by actual scalar four and retains
its original primary witness \(h_2\).

Source: derived here. -/
def rightFourFour : (layerScalarEndomorphism U primary 0 (4 : ℤ)).τ₃.hom.ker :=
  ⟨⟨probe 4, probe 2, by simpa only [pow_one] using primary_probe_values.2.1⟩, by
    apply Subtype.ext
    change (4 : ℤ) • probe 4 = 0
    rw [probe_zsmul, show (4 : ℤ) • (4 : A) = 0 by decide]
    all_goals
      apply ModuleCat.hom_ext
      exact LinearMap.toSpanSingleton_zero ℤ A⟩

/-- **The original middle two lift still maps to the actual old right value.**
The equation is \(g_0(m_0)=h_4\), with the retained original range values.

Source: derived here. -/
theorem middleTwo_maps_rightFourFour :
    (kernelLayerRangeSequence U primary 0).g middleTwo = (rightFourFour : _) := by
  apply Subtype.ext
  exact primary_probe_values.2.1

/-- **Scalar four kills the original middle two lift.**
The original left zero value maps to the actual secondary scalar-four
image of \(m_0\).

**Context.** The proved original equation \(4h_2=0\) is retained in
the range subtype; no boundary-zero outcome is assumed.

Source: derived here. -/
theorem zero_maps_quadruple_middleTwo :
    (kernelLayerRangeSequence U primary 0).f 0 =
      (layerScalarEndomorphism U primary 0 (4 : ℤ)).τ₂ middleTwo := by
  rw [(kernelLayerRangeSequence U primary 0).f.hom.map_zero]
  symm
  apply Subtype.ext
  exact quadruple_probe_two_zero

/-- **The actual scalar-four boundary vanishes on the old right value four.**
One has \(\partial_{0,4}(h_4)=0\), while its value on the new right
two value is already proved nonzero.

**Context.** The original middle two lift and actual left zero value
satisfy both native lift equations, so the concrete snake reader proves zero.

Source: derived here. -/
theorem scalarFour_boundary_old_four_zero :
    connectingCoordinates U primary 0 (4 : ℤ) rightFourFour = 0 := by
  have h := connectingCoordinates_apply_of_lift primary 0 4 rightFourFour middleTwo 0
    middleTwo_maps_rightFourFour zero_maps_quadruple_middleTwo
  exact h

/-- **The original native scalar-four connecting map is genuinely nonzero.**
The actual native map \(\delta_{0,4}\) is nonzero, reflected by its
proved coordinate value on the original right two probe.

Source: derived here. -/
theorem scalarFour_native_boundary_nonzero : nativeConnecting U primary 0 (4 : ℤ) ≠ 0 := by
  intro h
  exact scalarFour_coordinate_boundary_nonzero
    ((connectingCoordinates_zero_iff primary 0 (4 : ℤ)).mpr h)

end MathlibExtTest.NonflatZ8LayerBocksteinScalarFour
