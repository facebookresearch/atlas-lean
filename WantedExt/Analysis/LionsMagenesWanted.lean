/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Lions–Magenes continuity and energy identity for Bochner–Sobolev spaces

Every function in `L²(0, T; H¹₀(U))` whose distributional time derivative belongs to
`L²(0, T; H⁻¹(U))` has a continuous `L²(U)`-valued representative and satisfies the weak energy
differentiation formula.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., AMS, 2010,
  https://doi.org/10.1090/gsm/019: Section 5.9.2, Theorem 3 (More calculus), pp. 303–305.
* J.-L. Lions and E. Magenes, _Non-Homogeneous Boundary Value Problems and Applications_,
  Vol. I, Springer, 1972, Chapter 1, Theorem 3.1, p. 19.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.CylinderSobolev

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH10On)

/-- **Growth bound for a candidate `H⁻¹(U)` functional.** For `F : (ℝⁿ → ℝ) → ℝ`, the least `C`
with `|F v| ≤ C ‖v‖_{H¹(U)}` for every `v ∈ H¹₀(U)` (`MemH10On`), the `H¹` norm being
`sobolevNorm 1 2`; `⊤` if there is none. This is a growth bound, not a test for linearity: a
nonlinear `F` can have finite bound. Linearity of a candidate functional must be supplied
separately (see `MemL2Hminus1`).

Source: L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 5.9.2 (the dual space
`H⁻¹(U) = (H¹₀(U))'` with its dual operator norm). -/
noncomputable def hminus1Norm {n : ℕ} (U : Set (E n)) (F : (E n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0∞) (_ : ∀ v : E n → ℝ, MemH10On U v →
    ENNReal.ofReal |F v| ≤ C * sobolevNorm 1 2 U v), C

/-- **Scalar time norm of a candidate `L²(0,T;H⁻¹(U))` field.** The `L²(0, T)` norm of
`t ↦ ‖u'(t)‖`, where each `‖u'(t)‖` is the growth bound `hminus1Norm`. This measures the scalar
representative norm only; Bochner measurability of the dual-valued field is imposed separately
(see `MemL2Hminus1`).

Source: L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 5.9.2 (the Bochner space
`L²(0, T; H⁻¹(U))`). -/
noncomputable def l2Hminus1Norm {n : ℕ} (T : ℝ) (U : Set (E n))
    (u' : ℝ → (E n → ℝ) → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => hminus1Norm U (u' t)) 2 (volume.restrict (Ioo 0 T))

/-- **Class `L²(0, T; H⁻¹(U))` for representatives.** `u'(t)` is linear on `H¹₀(U)` for almost
every `t ∈ (0, T)`; each pairing `t ↦ u'(t)(v)` with `v ∈ H¹₀(U)` is almost everywhere strongly
measurable on `(0, T)`; and the scalar norm `t ↦ ‖u'(t)‖` (`hminus1Norm`) lies in `L²(0, T)`
(`MemLp` at exponent 2, which also gives its almost everywhere strong measurability). Together
these capture Bochner membership of the dual-valued field: a nonmeasurable sign times a fixed
functional fails pairing measurability, and a nonlinear map fails almost everywhere linearity.

Source: L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 5.9.2 (the Bochner space
`L²(0, T; H⁻¹(U))`). -/
def MemL2Hminus1 {n : ℕ} (T : ℝ) (U : Set (E n))
    (u' : ℝ → (E n → ℝ) → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v w : E n → ℝ, MemH10On U v → MemH10On U w →
    ∀ a b : ℝ, u' t (a • v + b • w) = a * u' t v + b * u' t w) ∧
  (∀ v : E n → ℝ, MemH10On U v →
    AEStronglyMeasurable (fun t => u' t v) (volume.restrict (Ioo 0 T))) ∧
  MemLp (fun t => hminus1Norm U (u' t)) 2 (volume.restrict (Ioo 0 T))

/-- **Weak time derivative in the `H⁻¹` sense.** `u'` is a weak derivative `∂ₜ u` of `u` when
`(t, x) ↦ u t x` is locally integrable on `(0, T) × U` and
`∬ u ∂ₜψ = -∫₀ᵀ u'(t)(ψ(t)) dt` over `(0, T) × U` for every `ψ ∈ C_c^∞((0, T) × U)`
(`IsCylinderTestFunction`), with `t ↦ u'(t)(ψ(t))` integrable on `(0, T)` for each such `ψ`.
This is a test identity only; dual-valuedness of `u'` (linearity, measurability) must be supplied
separately (see `MemL2Hminus1`).

Source: L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 5.9.2 (weak time
derivatives with values in `H⁻¹(U)`). -/
def IsWeakTimeDerivHminus1On {n : ℕ} (T : ℝ) (U : Set (E n))
    (u : ℝ → E n → ℝ) (u' : ℝ → (E n → ℝ) → ℝ) : Prop :=
  LocallyIntegrableOn (Function.uncurry u) (cylinder T U) ∧
  (∀ ψ : ℝ → E n → ℝ, IsCylinderTestFunction T U ψ →
    Integrable (fun t => u' t (ψ t)) (volume.restrict (Ioo 0 T))) ∧
  ∀ ψ : ℝ → E n → ℝ, IsCylinderTestFunction T U ψ →
    ∫ p in cylinder T U, u p.1 p.2 * timeDeriv ψ p.1 p.2 =
      -∫ t in Ioo 0 T, u' t (ψ t)

/-- **Lions–Magenes continuity and energy identity.** Let `U ⊆ ℝⁿ` be open and `T > 0`, with
`H⁻¹(U) = (H¹₀(U))'`. Suppose `u ∈ L²(0, T; H¹₀(U))` (`MemLqSobolev` with `MemH10On` almost
everywhere) has weak time derivative `u' ∈ L²(0, T; H⁻¹(U))` (`IsWeakTimeDerivHminus1On`,
`MemL2Hminus1`, which supplies linearity of each `u'(t)` almost everywhere on `(0, T)`). Then,
after redefinition on a null set in `[0, T]`, `u ∈ C([0, T]; L²(U))` (`MemCSobolev` with `k = 0`,
i.e. `H⁰(U) = L²(U)`), and for some constant `C = C(T) > 0` (chosen before `U`, `u` and `u'`,
so depending only on `T` with `n` fixed, as in the source),
`sup_{[0,T]} ‖u‖_{L²(U)} ≤ C (‖u‖_{L²(0,T;H¹₀(U))} + ‖u'‖_{L²(0,T;H⁻¹(U))})` (the supremum is the
maximum by continuity on the compact interval); moreover `t ↦ ‖u(t)‖²_{L²(U)}` is absolutely
continuous on `[0, T]` (`AbsolutelyContinuousOnInterval`) with `d/dt ‖u‖² = 2 ⟨u'(t), u(t)⟩`
almost everywhere on `(0, T)`.

This is Theorem 3 of L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 5.9.2,
pp. 303–305, i.e. Theorem 3.1 of J.-L. Lions and E. Magenes, _Non-Homogeneous Boundary Value
Problems and Applications_, Vol. I, Chapter 1, p. 19. In particular the continuous representative
has a well-defined `L²(U)` value at time zero for weak parabolic solutions. -/
theorem_wanted lionsMagenes_continuity_energy {n : ℕ} {T : ℝ} (hT : 0 < T) :
  ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (E n)} (hU : IsOpen U)
    (u : ℝ → E n → ℝ) (u' : ℝ → (E n → ℝ) → ℝ)
    (hu : MemLqSobolev 2 1 2 T U u)
    (hu0 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), MemH10On U (u t))
    (hderiv : IsWeakTimeDerivHminus1On T U u u')
    (hu'mem : MemL2Hminus1 T U u'),
    ∃ ũ : ℝ → E n → ℝ,
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ũ t = u t) ∧
      MemCSobolev 0 T U ũ ∧
      (⨆ t ∈ Icc 0 T, eLpNorm (ũ t) 2 (volume.restrict U)) ≤
        ENNReal.ofReal (C * ((lqSobolevNorm 2 1 2 T U u).toReal +
          (l2Hminus1Norm T U u').toReal)) ∧
      AbsolutelyContinuousOnInterval
        (fun t => (eLpNorm (ũ t) 2 (volume.restrict U)).toReal ^ 2) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt
        (fun t => (eLpNorm (ũ t) 2 (volume.restrict U)).toReal ^ 2)
        (2 * u' t (ũ t)) t

end MathlibExt.Analysis.PDE.CylinderSobolev
