/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Field–Feynman hard-scattering model at large transverse momentum -/

open MeasureTheory Set
open scoped BigOperators

namespace WantedExt.Physics

noncomputable def ffOmega (s t u : ℝ) : Set (ℝ × ℝ) :=
  let x₁ := -u / s
  let x₂ := -t / s
  let xa_min := x₁ / (1 - x₂)
  let xb_min : ℝ → ℝ := fun xa => xa * x₂ / (xa - x₁)
  {p | xa_min ≤ p.1 ∧ p.1 ≤ 1 ∧ xb_min p.1 ≤ p.2 ∧ p.2 ≤ 1}

noncomputable def ffZc (s t u : ℝ) (p : ℝ × ℝ) : ℝ :=
  (-t / s) / p.2 + (-u / s) / p.1

noncomputable def ffSHat (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 * s

noncomputable def ffTHat (s t u : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * t / ffZc s t u p

noncomputable def ffUHat (s t u : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * u / ffZc s t u p

noncomputable def ffF1 (Flavor : Type*) (s t u : ℝ) (G_A G_B D : Flavor → ℝ → ℝ)
    (dsig : Flavor → Flavor → ℝ → ℝ → ℝ) (a b : Flavor) (p : ℝ × ℝ) : ℝ :=
  G_A a p.1 * G_B b p.2 * D a (ffZc s t u p) * (1 / ffZc s t u p) *
    (1 / Real.pi) * dsig a b (ffSHat s p) (ffTHat s t u p)

noncomputable def ffF2 (Flavor : Type*) (s t u : ℝ) (G_A G_B D : Flavor → ℝ → ℝ)
    (dsig : Flavor → Flavor → ℝ → ℝ → ℝ) (a b : Flavor) (p : ℝ × ℝ) : ℝ :=
  G_A a p.1 * G_B b p.2 * D b (ffZc s t u p) * (1 / ffZc s t u p) *
    (1 / Real.pi) * dsig a b (ffSHat s p) (ffUHat s t u p)

/-- The Field–Feynman hard-scattering invariant cross section
`E dσ/d³p (A + B → h + X)` at large transverse momentum, as the incoherent
convolution of quark number densities in `A` and `B`, a quark–quark elastic
cross section, and the number density of hadrons `h` in the jet of the
scattered quark (Eq. (4.1)).

Fix `G_A a x dx` as the mean number of quarks of type `a` in `A` with
momentum fraction in `dx`, and `D c z dz` as the mean number of hadrons `h`
in the jet of `c` with momentum fraction in `dz`, with `G_A`, `G_B`, `D`
nonnegative on `(0, 1]` and `dsig ≥ 0`. For hadron momenta with
`s = (p_A + p_B)²`, `t = (p_A - p_h)²`, `u = (p_B - p_h)²`, with `0 < s`,
put `x₁ = -u/s` and `x₂ = -t/s`, assume `0 < x₁`, `0 < x₂` and
`x₁ + x₂ < 1`, and put `xa_min = x₁/(1 - x₂)` and
`xb_min xa = xa*x₂/(xa - x₁)`. The integration domain is
`Omega = {(xa, xb) : xa_min ≤ xa ≤ 1 ∧ xb_min xa ≤ xb ≤ 1}`. On `Omega`
put `zc = x₂/xb + x₁/xa`, `sHat = xa*xb*s`, `tHat = xa*t/zc` and
`uHat = xb*u/zc`, rendering `(p_a + p_b)²`, `(p_a - p_c)²` and
`(p_b - p_c)²` with `p_c = p_h/zc`. Masses are neglected. The observed
hadron `h` is fixed and implicit in `D`.

The scattering is elastic: the scattered quarks retain the flavors of the
incoming quarks, so for incoming flavors `a` from `A` and `b` from `B` the
fragmenting quark is the scattered `a` itself in the first case and the
scattered `b` itself in the second. The first-case contribution is
`∬_Omega G_A a xa * G_B b xb * D a zc * (1/zc) * (1/π) * dsig a b sHat tHat`,
and the second-case contribution is the same integral with `D b` and
`dsig a b sHat uHat` in place of `D a` and `dsig a b sHat tHat`. The full
model sums both cases over the finite incoming quark flavors:
`Eσ = ∑ a b, (∫_Omega f1 + ∫_Omega f2)`.

Convergence is assumed, not concluded: integrability of each `f1`, `f2` on
`Omega` for every flavor pair is the hypothesis `hint`, and the defining
condition is exactly `Eσ = ∑ a b, (∫_Omega f1 + ∫_Omega f2)`. The source
states no finiteness result.

`0 < zc ≤ 1` on `Omega` and `sHat + tHat + uHat = 0` follow from these
definitions (the limits are determined such that `xa`, `xb` and `zc` lie
between `0` and `1`); they are recorded here, not as separate formal claims.
`0 < s` renders the physical `s = (p_A + p_B)² > 0` region. The finite
`Flavor` type renders the sum over quark flavors. The phenomenological fit
of the quark–quark cross section is not part of the definition.

Sources: R. D. Field and R. P. Feynman, *Quark elastic scattering as a
source of high-transverse-momentum mesons*, Physical Review D 15 (1977),
2590–2616, Sec. II A and Eqs. (2.2a–c), Sec. III A and Eq. (3.1), Sec. IV A
and Eqs. (4.1)–(4.5b), pp. 2590–2591 and 2601–2602,
https://doi.org/10.1103/PhysRevD.15.2590, open copy
https://authors.library.caltech.edu/records/sh6yj-zya21; R. P. Feynman,
R. D. Field and G. C. Fox, *Quantum-chromodynamic approach for the
large-transverse-momentum production of particles and jets*, Physical Review
D 18 (1978), 3320–3343, abstract,
https://doi.org/10.1103/PhysRevD.18.3320, open copy
https://authors.library.caltech.edu/records/a8xmb-q6107. -/
public def_wanted fieldFeynman_hardScattering
    (Flavor : Type*) [Fintype Flavor]
    (s t u : ℝ) (hs : 0 < s)
    (hx₁ : 0 < -u / s) (hx₂ : 0 < -t / s) (hx₁₂ : -u / s + -t / s < 1)
    (G_A G_B : Flavor → ℝ → ℝ)
    (D : Flavor → ℝ → ℝ)
    (dsig : Flavor → Flavor → ℝ → ℝ → ℝ)
    (hG_A : ∀ a x, x ∈ Ioc (0 : ℝ) 1 → 0 ≤ G_A a x)
    (hG_B : ∀ b x, x ∈ Ioc (0 : ℝ) 1 → 0 ≤ G_B b x)
    (hD : ∀ c z, z ∈ Ioc (0 : ℝ) 1 → 0 ≤ D c z)
    (hdsig : ∀ a b sh th, 0 ≤ dsig a b sh th)
    (hint : ∀ a b, IntegrableOn (ffF1 Flavor s t u G_A G_B D dsig a b)
      (ffOmega s t u) ∧
      IntegrableOn (ffF2 Flavor s t u G_A G_B D dsig a b) (ffOmega s t u)) :
    { Eσ : ℝ //
      Eσ = ∑ a, ∑ b,
        ((∫ p in ffOmega s t u, ffF1 Flavor s t u G_A G_B D dsig a b p ∂volume) +
          (∫ p in ffOmega s t u, ffF2 Flavor s t u G_A G_B D dsig a b p ∂volume)) }

end WantedExt.Physics
