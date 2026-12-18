/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeKernelCokernelBridge
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Original module bridge kernels and images are actual intersections and quotient images

The original kernel subtype followed by the original quotient map
gives the linear bridge. Its kernel, carrier image and range are derived
from native quotient membership and the original submodule maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vV

namespace MathlibExt.KernelCokernelBridge

variable {R : Type uR} [Ring R] {V : Type vV} [AddCommGroup V] [Module R V]

/-- **The original module kernel projects to its original quotient by the range.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). The ring and carrier universes
are independent; all submodules and quotients retain the original \(V\).

For \(d\in\operatorname{End}_R V\), define \(\beta_R:\ker d\to V/\operatorname{range}d\)
by the native subtype and native mkQ. It sends each actual kernel element \(q\) to \([q]\).

Source: derived here.
-/
def moduleBridge (d : Module.End R V) : d.ker →ₗ[R] V ⧸ d.range :=
  d.range.mkQ.comp d.ker.subtype

/-- **The original linear bridge retains its actual kernel representative.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). The ring and carrier universes
are independent; all submodules and quotients retain the original \(V\).

For \(q\in\ker d\), the exact value is \(\beta_R(q)=[q]\), in the original
quotient by \(\operatorname{range}d\).

Source: derived here.
-/
theorem moduleBridge_value (d : Module.End R V) (q : d.ker) :
    moduleBridge d q = d.range.mkQ (q : V) := rfl

/-- **The actual bridge kernel is the pullback of the original range.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). The ring and carrier universes
are independent; all submodules and quotients retain the original \(V\).

For \(d\), native quotient zero membership gives
\(\ker\beta_R=\operatorname{range}d\mathbin{\mathrm{comap}}\iota_{\ker d}\).
This uses the actual original kernel subtype.

Source: derived here.
-/
theorem moduleBridge_ker (d : Module.End R V) :
    (moduleBridge d).ker = d.range.comap d.ker.subtype := by
  apply Submodule.ext
  intro q
  change d.range.mkQ (q : V) = 0 ↔ (q : V) ∈ d.range
  exact Submodule.Quotient.mk_eq_zero

/-- **The original bridge-kernel carrier image is the actual kernel/range intersection.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). The ring and carrier universes
are independent; all submodules and quotients retain the original \(V\).

For \(d\), the native map under the original subtype satisfies
\((\ker\beta_R).\mathrm{map}(\iota_{\ker d})=\ker d\cap\operatorname{range}d\).
Every witness remains an original carrier element.

Source: derived here.
-/
theorem moduleBridge_ker_image (d : Module.End R V) :
    (moduleBridge d).ker.map d.ker.subtype = d.ker ⊓ d.range := by
  apply Submodule.ext
  intro x
  change (∃ q : d.ker, q ∈ (moduleBridge d).ker ∧ (q : V) = x) ↔
    x ∈ d.ker ∧ x ∈ d.range
  constructor
  · rintro ⟨q, hq, rfl⟩
    change d.range.mkQ (q : V) = 0 at hq
    exact ⟨q.property, Submodule.Quotient.mk_eq_zero.mp hq⟩
  · rintro ⟨hk, hr⟩
    refine ⟨⟨x, hk⟩, ?_, rfl⟩
    change d.range.mkQ x = 0
    exact Submodule.Quotient.mk_eq_zero.mpr hr

/-- **The bridge range is the original kernel image in the actual range quotient.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). The ring and carrier universes
are independent; all submodules and quotients retain the original \(V\).

For \(d\), the native image identity is
\(\operatorname{range}\beta_R=(\ker d).\mathrm{map}(\operatorname{mkQ}_{\operatorname{range}d})\).

Source: derived here.
-/
theorem moduleBridge_range (d : Module.End R V) :
    (moduleBridge d).range = d.ker.map d.range.mkQ := by
  rw [moduleBridge, LinearMap.range_comp, Submodule.range_subtype]

/-- **The original module bridge vanishes exactly when its kernel lies in its range.**
Fix an arbitrary ring \(R\), an \(R\)-module \(V\), and
\(d\in\operatorname{End}_R V\). The ring and carrier universes
are independent; all submodules and quotients retain the original \(V\).

For \(d\), one has \(\beta_R=0\iff\ker d\le\operatorname{range}d\), by the
actual quotient class map. This is a characterization, not a result-zero premise.

Source: derived here.
-/
theorem moduleBridge_eq_zero_iff (d : Module.End R V) :
    moduleBridge d = 0 ↔ d.ker ≤ d.range := by
  constructor
  · intro h x hx
    have hv := LinearMap.congr_fun h (⟨x, hx⟩ : d.ker)
    exact Submodule.Quotient.mk_eq_zero.mp hv
  · intro h
    apply LinearMap.ext
    intro q
    exact Submodule.Quotient.mk_eq_zero.mpr (h q.property)

end MathlibExt.KernelCokernelBridge
