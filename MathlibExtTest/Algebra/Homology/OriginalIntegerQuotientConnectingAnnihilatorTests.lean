/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.OriginalIntegerQuotientConnectingTests
public import MathlibExt.LinearAlgebra.OriginalQuotientConnectingAnnihilator

/-!
# Actual six-torsion of the original integer-quotient connecting map

The original coefficient is the actual associated-step quotient of integers by
the span of six. Integer six kills every original quotient class, and therefore
kills the actual original identity-cone boundary in its earned coordinates.
Scalar two and scalar three do not kill that boundary. Thus the annihilator law
is tested on a genuinely nonzero original connecting morphism, with explicit
original coefficient quotient values.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OriginalIntegerAssociatedStep
open CochainComplex.OriginalIntegerQuotientConnecting

namespace OriginalIntegerQuotientConnectingAnnihilator

/-- **Integer six kills every original associated-step quotient class.**

For every actual \(x\in G=P/(Q\cap P)\), \(6x=0\) follows from the
original lower step \(Q=\operatorname{span}\{6\}\).

Source: derived here.
-/
theorem six_smul_class (x : G) : (6 : ℤ) • x = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective x
  change Submodule.Quotient.mk ((6 : ℤ) • x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  change 6 * x.val ∈ Q
  have h6 : (6 : ℤ) ∈ Q := Submodule.subset_span (by simp)
  have hx : x.val * 6 ∈ Q := Q.smul_mem x.val h6
  simpa only [mul_comm] using hx

/-- **Actual scalar-six original connecting readout is zero.**

The actual original boundary satisfies \(R(6δ)=0\), because integer six
kills every original quotient coefficient value.

Source: derived here.
-/
theorem six_boundary_readout : readout ((6 : ℤ) • δ) = 0 := by
  rw [readout_zsmul]
  apply ModuleCat.hom_ext
  ext x
  exact six_smul_class x

/-- **The actual original connecting boundary is killed by six.**

The native original \(δ\) satisfies \(6δ=0\), using its earned source and
target coordinate isomorphisms, with no annihilator premise on the map itself.

Source: derived here.
-/
theorem six_boundary_zero : (6 : ℤ) • δ = 0 := by
  apply (cancel_epi sourceIso.inv).1
  apply (cancel_mono targetIso.hom).1
  change (sourceIso.inv ≫ ((6 : ℤ) • δ)) ≫ targetIso.hom =
    (sourceIso.inv ≫ (0 : S.X₃.homology (-1) ⟶ S.X₁.homology 0)) ≫ targetIso.hom
  rw [Category.assoc]
  change readout ((6 : ℤ) • δ) = _
  rw [six_boundary_readout]
  simp only [CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

/-- **Scalar two does not annihilate the actual original boundary.**

The actual \(2δ\neq0\) has its original class-one quotient readout nonzero.

Source: derived here.
-/
theorem two_boundary_ne_zero : (2 : ℤ) • δ ≠ 0 := by
  intro h
  apply two_boundary_readout_class_one_ne_zero
  rw [h]
  simp only [readout, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp,
    ModuleCat.hom_zero, LinearMap.zero_apply]

/-- **Scalar three does not annihilate the actual original boundary.**

The original class-one readout of \(3δ\) has actual residue three modulo six.

Source: derived here.
-/
theorem three_boundary_ne_zero : (3 : ℤ) • δ ≠ 0 := by
  intro h
  have hh := congrArg (fun f => quotientResidue ((readout f).hom (cls 1))) h
  rw [readout_zsmul] at hh
  change quotientResidue ((3 : ℤ) • cls 1) = 0 at hh
  rw [map_smul, quotientResidue_cls] at hh
  norm_num [zsmul_eq_mul] at hh

end OriginalIntegerQuotientConnectingAnnihilator
