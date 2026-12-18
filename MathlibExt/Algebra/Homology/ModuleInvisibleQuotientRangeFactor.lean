/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Original module coefficients retain independent-world quotient and range factors

The original quotient by the source kernel and the original target
range retain the actual coefficient. Native liftQ and codRestrict
construct the factor for independently sized module carriers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vV vW

namespace MathlibExt.BoundaryInvisible

variable {R : Type uR} [Ring R]
variable {V : Type vV} [AddCommGroup V] [Module R V]
variable {W : Type vW} [AddCommGroup W] [Module R W]

/-- **The original module coefficient has its actual quotient-to-range factor.**
Fix an arbitrary ring \(R\), modules \(V,W\) with independent carrier
universes, and original endomorphisms \(d\) and \(e\). All raw
linear maps, submodules and quotients are those of the original modules.

For \(d\in\mathrm{End}_R V\), \(e\in\mathrm{End}_R W\), and original
\(f:V\to_R W\) with \(\ker d\le\ker f\), \(\mathrm{range}\,f\le\mathrm{range}\,e\),
native liftQ and codRestrict give \(m_f:V/\ker d\to_R\mathrm{range}\,e\).

Source: derived here.
-/
def moduleInvisibleMiddle (d : Module.End R V) (e : Module.End R W) (f : V →ₗ[R] W)
    (hk : d.ker ≤ f.ker) (hr : f.range ≤ e.range) : V ⧸ d.ker →ₗ[R] e.range :=
  LinearMap.codRestrict e.range (d.ker.liftQ f hk) (by
    intro q
    obtain ⟨x, rfl⟩ := d.ker.mkQ_surjective q
    exact hr ⟨x, rfl⟩)

/-- **Every original quotient representative retains its actual coefficient value.**
Fix an arbitrary ring \(R\), modules \(V,W\) with independent carrier
universes, and original endomorphisms \(d\) and \(e\). All raw
linear maps, submodules and quotients are those of the original modules.

For \(x\in V\), the range-subtype carrier of \(m_f([x])\) is exactly
\(f(x)\in W\), with its original range witness.

Source: derived here.
-/
theorem moduleInvisibleMiddle_value (d : Module.End R V) (e : Module.End R W)
    (f : V →ₗ[R] W) (hk : d.ker ≤ f.ker) (hr : f.range ≤ e.range) (x : V) :
    (moduleInvisibleMiddle d e f hk hr (d.ker.mkQ x) : W) = f x := rfl

/-- **The original quotient projection and range inclusion recover the module coefficient.**
Fix an arbitrary ring \(R\), modules \(V,W\) with independent carrier
universes, and original endomorphisms \(d\) and \(e\). All raw
linear maps, submodules and quotients are those of the original modules.

The actual native linear maps satisfy \(\iota_{\mathrm{range}\,e}m_f\pi_{\ker d}=f\),
on the original independently sized module carriers.

Source: derived here.
-/
theorem moduleInvisibleMiddle_fac (d : Module.End R V) (e : Module.End R W)
    (f : V →ₗ[R] W) (hk : d.ker ≤ f.ker) (hr : f.range ≤ e.range) :
    e.range.subtype.comp ((moduleInvisibleMiddle d e f hk hr).comp d.ker.mkQ) = f := by
  apply LinearMap.ext
  intro x
  rfl

/-- **The actual original quotient-range factor is unique.**
Fix an arbitrary ring \(R\), modules \(V,W\) with independent carrier
universes, and original endomorphisms \(d\) and \(e\). All raw
linear maps, submodules and quotients are those of the original modules.

For \(a:V/\ker d\to_R\mathrm{range}\,e\) whose original projection/inclusion
composite equals \(f\), one has \(a=m_f\), by native quotient surjectivity and subtype equality.

Source: derived here.
-/
theorem moduleInvisibleMiddle_unique (d : Module.End R V) (e : Module.End R W)
    (f : V →ₗ[R] W) (hk : d.ker ≤ f.ker) (hr : f.range ≤ e.range)
    (a : V ⧸ d.ker →ₗ[R] e.range)
    (ha : e.range.subtype.comp (a.comp d.ker.mkQ) = f) :
    a = moduleInvisibleMiddle d e f hk hr := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := d.ker.mkQ_surjective q
  apply Subtype.ext
  exact LinearMap.congr_fun ha x

/-- **Actual quotient-range coefficients retain original addition.**
Fix an arbitrary ring \(R\), modules \(V,W\) with independent carrier
universes, and original endomorphisms \(d\) and \(e\). All raw
linear maps, submodules and quotients are those of the original modules.

For original \(f,g\) satisfying their two displayed kernel/range inclusions,
\(m_{f+g}=m_f+m_g\). The hypotheses of the sum are derived from native kernels and ranges.

Source: derived here.
-/
theorem moduleInvisibleMiddle_add (d : Module.End R V) (e : Module.End R W)
    (f g : V →ₗ[R] W) (hkf : d.ker ≤ f.ker) (hkg : d.ker ≤ g.ker)
    (hrf : f.range ≤ e.range) (hrg : g.range ≤ e.range) :
    moduleInvisibleMiddle d e (f + g)
      (by intro x hx; change f x + g x = 0; rw [hkf hx, hkg hx, zero_add])
      (by rintro x ⟨y, rfl⟩; exact e.range.add_mem (hrf ⟨y, rfl⟩) (hrg ⟨y, rfl⟩)) =
      moduleInvisibleMiddle d e f hkf hrf + moduleInvisibleMiddle d e g hkg hrg := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := d.ker.mkQ_surjective q
  apply Subtype.ext
  rfl

/-- **Actual middle-factor equality detects original module-coefficient equality.**
Fix an arbitrary ring \(R\), modules \(V,W\) with independent carrier
universes, and original endomorphisms \(d\) and \(e\). All raw
linear maps, submodules and quotients are those of the original modules.

If original \(f,g\) have equal quotient-to-range factors, then \(f=g\).
The proof evaluates original classes and their original range-subtype carriers.

Source: derived here.
-/
theorem moduleInvisibleMiddle_detects_equality (d : Module.End R V) (e : Module.End R W)
    (f g : V →ₗ[R] W) (hkf : d.ker ≤ f.ker) (hkg : d.ker ≤ g.ker)
    (hrf : f.range ≤ e.range) (hrg : g.range ≤ e.range)
    (h : moduleInvisibleMiddle d e f hkf hrf = moduleInvisibleMiddle d e g hkg hrg) :
    f = g := by
  apply LinearMap.ext
  intro x
  have hs := LinearMap.congr_fun h (d.ker.mkQ x)
  exact congrArg (fun q : e.range => (q : W)) hs

end MathlibExt.BoundaryInvisible
