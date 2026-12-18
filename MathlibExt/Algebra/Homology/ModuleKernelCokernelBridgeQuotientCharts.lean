/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ModuleKernelCokernelBridgeSubobjects
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Native module bridge quotients retain the original intersection and sum

The native first and third module isomorphism theorems identify the
bridge image quotient and cokernel. The actual bridge kernel is flattened
to the original kernel/range intersection, retaining every carrier element.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vV

namespace MathlibExt.KernelCokernelBridge

variable {R : Type uR} [Ring R] {V : Type vV} [AddCommGroup V] [Module R V]

/-- **The original bridge kernel flattens to the actual kernel/range intersection.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). Write
\(\beta_R=\operatorname{mkQ}_{\operatorname{range}d}\circ\iota_{\ker d}\).

For \(d\in\operatorname{End}_R V\), the actual subtype
\(\ker(\beta_R)\subset\ker d\) is linearly equivalent to
\(\ker d\cap\operatorname{range}d\subset V\), with identical original carrier value.

Source: derived here.
-/
def moduleBridgeKernelIntersectionEquiv (d : Module.End R V) :
    (moduleBridge d).ker ≃ₗ[R] (d.ker ⊓ d.range) where
  toFun q := ⟨q.val.val, q.val.property, Submodule.Quotient.mk_eq_zero.mp q.property⟩
  invFun q := ⟨⟨q.val, q.property.1⟩, Submodule.Quotient.mk_eq_zero.mpr q.property.2⟩
  left_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; rfl
  map_add' q r := rfl
  map_smul' r q := rfl

/-- **The intersection chart keeps the original bridge-kernel carrier.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). Write
\(\beta_R=\operatorname{mkQ}_{\operatorname{range}d}\circ\iota_{\ker d}\).

For \(q\in\ker\beta_R\), the flattened intersection element has carrier
exactly \(q.\mathrm{val}.\mathrm{val}\in V\), with its original two membership witnesses.

Source: derived here.
-/
theorem moduleBridgeKernelIntersectionEquiv_value (d : Module.End R V)
    (q : (moduleBridge d).ker) :
    (moduleBridgeKernelIntersectionEquiv d q : V) = (q.val : V) := rfl

/-- **The original kernel quotient identifies with the actual bridge image.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). Write
\(\beta_R=\operatorname{mkQ}_{\operatorname{range}d}\circ\iota_{\ker d}\).

For \(d\), the native first isomorphism theorem gives
\((\ker d)/\ker\beta_R\simeq_R\operatorname{range}\beta_R\), retaining the original class map.

Source: derived here.
-/
def moduleBridgeImageQuotientChart (d : Module.End R V) :
    (d.ker ⧸ (moduleBridge d).ker) ≃ₗ[R] (moduleBridge d).range :=
  LinearMap.quotKerEquivRange (moduleBridge d)

/-- **The bridge cokernel is the original quotient by the range/kernel sum.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). Write
\(\beta_R=\operatorname{mkQ}_{\operatorname{range}d}\circ\iota_{\ker d}\).

For \(d\), the actual iterated quotient satisfies
\((V/\operatorname{range}d)/\operatorname{range}\beta_R\simeq_R
V/(\operatorname{range}d+\ker d)\), by native quotient isomorphisms and the earned image equality.

Source: derived here.
-/
def moduleBridgeCokernelSumChart (d : Module.End R V) :
    ((V ⧸ d.range) ⧸ (moduleBridge d).range) ≃ₗ[R] V ⧸ (d.range ⊔ d.ker) :=
  Submodule.quotEquivOfEq _ _ (moduleBridge_range d) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup d.range d.ker

/-- **The native bridge kernel/image row is short exact on its original modules.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). Write
\(\beta_R=\operatorname{mkQ}_{\operatorname{range}d}\circ\iota_{\ker d}\).

For \(d\), the native range restriction of \(\beta_R\) is surjective; hence
\(\ker(\beta_R.\mathrm{rangeRestrict})\to\ker d\to\operatorname{range}\beta_R\)
is the actual native short exact row, with no image or flatness premise.

Source: derived here.
-/
theorem moduleBridgeKernelImage_shortExact (d : Module.End R V) :
    (moduleBridge d).rangeRestrict.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer (LinearMap.surjective_rangeRestrict (moduleBridge d))

/-- **The native bridge image/cokernel row is also short exact.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). Write
\(\beta_R=\operatorname{mkQ}_{\operatorname{range}d}\circ\iota_{\ker d}\).

For the actual image \(p=\operatorname{range}\beta_R\subset V/\operatorname{range}d\),
the native quotient row is short exact; the preceding chart retains its
original sum-quotient target.

Source: derived here.
-/
theorem moduleBridgeImageCokernel_shortExact (d : Module.End R V) :
    (moduleBridge d).range.mkQ.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer (moduleBridge d).range.mkQ_surjective

end MathlibExt.KernelCokernelBridge
