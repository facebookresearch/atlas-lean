/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.SemilinearPrincipalTorCommonCarrier
public import MathlibExtTest.Algebra.Homology.NegativeCyclic.SemilinearModSixTransportControls
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Actual source Tor torsion and target-kernel transport over a noninjective ring map

Use the actual reduction $\sigma:\mathbb Z\to\mathbb Z/6$ and take
the source coefficient module to be native restriction of the target
six-element module. The identity coefficient map is semilinear over
$\sigma$ and bijective on underlying coefficients.

Scalar two is left regular over $\mathbb Z$ but its image is not left
regular in $\mathbb Z/6$. The source principal first-Tor group contains
the actual nonzero class of coefficient three. Its semilinear scalar-
kernel image is nonzero, without asserting a target Tor computation
that would require the missing target regularity. Scalar five is regular
in both rings and satisfies the explicit presentation hypotheses.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex.NegativeCyclic SemilinearScalar ModuleCat.RegularElement

namespace SemilinearRegularTorControls

/-- **Actual target coefficient module over the six-element ring.**

The target coefficient is the native regular module $N=\mathbb Z/6$.

Source: derived here. -/
abbrev targetCoefficient : ModuleCat (ZMod 6) := ModuleCat.of (ZMod 6) (ZMod 6)

/-- **Actual native restriction of the target coefficients to the integers.**

The source coefficient $M=\operatorname{Res}_\sigma N$ has the same
underlying group and native action $r\cdot m=\sigma(r)m$.

Source: derived here. -/
abbrev sourceCoefficient : ModuleCat ℤ :=
  (ModuleCat.restrictScalars semilinearModSixRingMap).obj targetCoefficient

/-- **Actual bijective semilinear identity on restricted coefficients.**

The coefficient map retains each original element and is semilinear over
$\sigma$ by the native restriction-of-scalars action equation.

Source: derived here. -/
def coefficient : sourceCoefficient →ₛₗ[semilinearModSixRingMap] targetCoefficient where
  toFun := fun m => m
  map_add' := by intro m n; rfl
  map_smul' := by
    intro r m
    exact ModuleCat.restrictScalars.smul_def semilinearModSixRingMap r m

/-- **Concrete coefficient bijectivity independent of ring-map injectivity.**

The actual coefficient map is bijective because it is the identity on
underlying elements; the original ring map is still noninjective.

Source: derived here. -/
theorem coefficient_bijective : Function.Bijective coefficient := by
  constructor
  · intro m n h; exact h
  · intro n; exact ⟨n, rfl⟩

/-- **Actual source left regularity of integer scalar two.**

Left multiplication by two is injective on the original integer ring.

Source: derived here. -/
theorem two_leftRegular : IsLeftRegular (2 : ℤ) := by
  intro b c h
  omega

/-- **Actual failure of target left regularity of the same scalar.**

The original target coefficient three is nonzero and satisfies
$\sigma(2)\cdot3=0$. Thus the image scalar is not left regular in
the actual six-element ring, despite source regularity.

Source: derived here. -/
theorem image_two_not_leftRegular : ¬ IsLeftRegular (semilinearModSixRingMap 2) := by
  intro h
  have hs : semilinearModSixRingMap 2 * (3 : ZMod 6) =
      semilinearModSixRingMap 2 * 0 := by norm_num [semilinearModSixRingMap]
  have hz := h hs
  norm_num at hz

/-- **Actual original source scalar-kernel coefficient three.**

The native restricted integer action gives $2\cdot3=0$ on the actual
source coefficient module. This defines an original kernel element.

Source: derived here. -/
def sourceKernelThree : SemilinearScalar.kernel (M := sourceCoefficient) (2 : ℤ) :=
  ⟨(3 : ZMod 6), by
    change semilinearModSixRingMap 2 • (3 : ZMod 6) = 0
    norm_num [semilinearModSixRingMap]⟩

/-- **Nonzero actual original source kernel coefficient.**

The source kernel element has original underlying coefficient three,
which is nonzero in the actual six-element group.

Source: derived here. -/
theorem sourceKernelThree_ne_zero : sourceKernelThree ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [sourceKernelThree] at hv

/-- **Actual semilinear target-kernel image of the nonzero source coefficient.**

The original semilinear kernel map sends coefficient three to the same
nonzero target coefficient. This requires no target regularity assumption.

Source: derived here. -/
theorem targetKernelThree_ne_zero :
    SemilinearScalar.kernelMap semilinearModSixRingMap 2 coefficient sourceKernelThree ≠ 0 :=
  SemilinearScalar.kernelMap_ne_zero_of_injective semilinearModSixRingMap 2 coefficient
    coefficient_bijective.1 sourceKernelThree sourceKernelThree_ne_zero

/-- **Actual native source principal Tor-one class with coefficient three.**

The original integer scalar two is left regular, so the published source
presentation computes Tor-one by the actual scalar kernel. The inverse
of that earned computation produces the original class of coefficient three.

Source: derived here. -/
def sourceTorThree :
    ((rightTensorGroup.{0, 0} ℤ sourceCoefficient).leftDerived 1).obj
      (quotient.{0, 0} ℤ 2) :=
  (principalRightTorOneIso.{0, 0} ℤ sourceCoefficient 2 two_leftRegular).inv.hom sourceKernelThree

/-- **Genuine nonzero native source Tor-one torsion class.**

The actual source Tor-one class is nonzero because its earned original
kernel readout is the nonzero source coefficient three.

Source: derived here. -/
theorem sourceTorThree_ne_zero : sourceTorThree ≠ 0 := by
  intro h
  apply sourceKernelThree_ne_zero
  have hi := congrArg
    (principalRightTorOneIso.{0, 0} ℤ sourceCoefficient 2 two_leftRegular).hom.hom h
  simpa [sourceTorThree] using hi

/-- **Actual original scalar-five regularity in the integer ring.**

Left multiplication by five is injective on the source integers.

Source: derived here. -/
theorem five_leftRegular : IsLeftRegular (5 : ℤ) := by
  intro b c h
  omega

/-- **Actual scalar-five target regularity earned from its unit equation.**

The target image of five squares to one in $\mathbb Z/6$, so left
multiplication by that image is injective. This supplies the actual
regularity hypothesis needed for the target principal Tor computation.

Source: derived here. -/
theorem image_five_leftRegular : IsLeftRegular (semilinearModSixRingMap 5) := by
  intro b c h
  have hh : semilinearModSixRingMap 5 * semilinearModSixRingMap 5 = 1 := by
    norm_num [semilinearModSixRingMap]
  have h' := congrArg (fun x => semilinearModSixRingMap 5 * x) h
  simpa only [← mul_assoc, hh, one_mul] using h'

/-- **Actual scalar-five first-Tor transport with both regularity conditions proved.**

The actual semilinear coefficient map defines the source-to-target
principal first-Tor map at scalar five, using the earned source and
target regularity proofs. No general regularity transport is imposed.

Source: derived here. -/
def scalarFiveTorMap :=
  semilinearPrincipalTorOneMap semilinearModSixRingMap sourceCoefficient targetCoefficient
    5 five_leftRegular image_five_leftRegular coefficient

end SemilinearRegularTorControls
