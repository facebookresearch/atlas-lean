/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.NhdsWithin

/-!
# Acoustic and optical phonon dispersion of the one-dimensional diatomic chain

A one-dimensional harmonic chain of alternating masses `M1 ≥ M2 > 0` coupled by springs `K > 0`
with cell spacing `a > 0` has an acoustic and an optical phonon branch with sound speed
`vs = a * sqrt (K / (2 * (M1 + M2)))` and, when `M1 > M2`, a forbidden frequency gap
`(sqrt (2 * K / M1), sqrt (2 * K / M2))`. When `M1 = M2`, the gap closes and the two branches
fold the monatomic dispersion onto the first Brillouin zone `[-π/a, π/a]`.

## Main declarations

* `diatomicAcousticBranch`: the acoustic branch `ω₋(k)`.
* `diatomicOpticalBranch`: the optical branch `ω₊(k)`.
* `diatomicSoundSpeed`: the long-wavelength sound speed `vs`.
* `IsDiatomicNormalMode`: the Bloch travelling-wave normal-mode equations.
* `diatomicChain_dispersion`: eigenfrequencies, branch values, sound speed, gap and folding.

## Sources

* M. Born and K. Huang, *Dynamical Theory of Crystal Lattices* (Oxford University Press, 1954),
  Chapter II, Section 5.
* N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976),
  Chapter 22, Eqs. (22.34)–(22.42), pp. 433–437.
* C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 4,
  Eqs. (19)–(24), pp. 96–99.
-/

@[expose] public section

namespace WantedExt.Physics.DiatomicChainDispersion

/-- **Acoustic phonon branch of the one-dimensional diatomic chain** (Ashcroft and Mermin,
*Solid State Physics*, Chapter 22, Eqs. (22.34)–(22.42); Kittel, *Introduction to Solid State
Physics*, 8th ed., Chapter 4, Eqs. (19)–(24)).

`diatomicAcousticBranch M1 M2 K a k` is the lower eigenfrequency `ω₋(k)` of the Bloch
travelling-wave problem at wavevector `k`, for masses `M1 ≥ M2 > 0`, spring constant `K > 0`
and cell spacing `a > 0`:
`ω₋(k) ^ 2 = K * (1 / M1 + 1 / M2) - K * sqrt ((1 / M1 + 1 / M2) ^ 2 - 4 * sin (k * a / 2) ^ 2 /
(M1 * M2))`. The value is the nonnegative square root (`Real.sqrt`) of the displayed
right-hand side. -/
noncomputable def diatomicAcousticBranch (M1 M2 K a k : ℝ) : ℝ :=
  Real.sqrt (K * (1 / M1 + 1 / M2) -
    K * Real.sqrt ((1 / M1 + 1 / M2) ^ 2 - 4 * (Real.sin (k * a / 2)) ^ 2 / (M1 * M2)))

/-- **Optical phonon branch of the one-dimensional diatomic chain** (Ashcroft and Mermin,
*Solid State Physics*, Chapter 22, Eqs. (22.34)–(22.42); Kittel, *Introduction to Solid State
Physics*, 8th ed., Chapter 4, Eqs. (19)–(24)).

`diatomicOpticalBranch M1 M2 K a k` is the upper eigenfrequency `ω₊(k)` of the Bloch
travelling-wave problem at wavevector `k`, for masses `M1 ≥ M2 > 0`, spring constant `K > 0`
and cell spacing `a > 0`:
`ω₊(k) ^ 2 = K * (1 / M1 + 1 / M2) + K * sqrt ((1 / M1 + 1 / M2) ^ 2 - 4 * sin (k * a / 2) ^ 2 /
(M1 * M2))`. The value is the nonnegative square root (`Real.sqrt`) of the displayed
right-hand side. -/
noncomputable def diatomicOpticalBranch (M1 M2 K a k : ℝ) : ℝ :=
  Real.sqrt (K * (1 / M1 + 1 / M2) +
    K * Real.sqrt ((1 / M1 + 1 / M2) ^ 2 - 4 * (Real.sin (k * a / 2)) ^ 2 / (M1 * M2)))

/-- **Long-wavelength sound speed of the diatomic chain** (Ashcroft and Mermin, *Solid State
Physics*, Chapter 22).

`diatomicSoundSpeed M1 M2 K a` is `vs = a * sqrt (K / (2 * (M1 + M2)))`. For `M1 ≥ M2 > 0`,
`K > 0` and `a > 0` it is the long-wavelength slope of the acoustic branch at the zone center
(see `diatomicChain_dispersion`): `ω₋(k) / |k| → vs` as `k → 0` with `k ≠ 0`. -/
noncomputable def diatomicSoundSpeed (M1 M2 K a : ℝ) : ℝ :=
  a * Real.sqrt (K / (2 * (M1 + M2)))

/-- **Bloch travelling-wave normal-mode equations of the diatomic chain** (Ashcroft and Mermin,
*Solid State Physics*, Chapter 22, Eqs. (22.34)–(22.42)).

`IsDiatomicNormalMode M1 M2 K a k ω U V` holds when the amplitudes `(U, V) ≠ 0` satisfy the
`2 × 2` Hermitian generalized eigenvalue problem from the harmonic equations of motion
`M1 * u_ddot n = K * (v n + v (n - 1) - 2 * u n)` and
`M2 * v_ddot n = K * (u (n + 1) + u n - 2 * v n)` under the Bloch ansatz
`(u n t, v n t) = (U, V) * exp (i * (k * n * a - ω * t))`, namely
`(2 * K - ω ^ 2 * M1) * U = K * (1 + exp (-i * k * a)) * V` and
`K * (1 + exp (i * k * a)) * U = (2 * K - ω ^ 2 * M2) * V`. -/
def IsDiatomicNormalMode (M1 M2 K a k ω : ℝ) (U V : ℂ) : Prop :=
  (2 * K - ω ^ 2 * M1) * U - K * (1 + Complex.exp (-(k * a) * Complex.I)) * V = 0 ∧
    -(K * (1 + Complex.exp ((k * a) * Complex.I))) * U +
      (2 * K - ω ^ 2 * M2) * V = 0 ∧
    (U ≠ 0 ∨ V ≠ 0)

/-- **Acoustic and optical phonon dispersion of a one-dimensional harmonic diatomic chain**
(Born and Huang, *Dynamical Theory of Crystal Lattices*, Chapter II, Section 5; Ashcroft and
Mermin, *Solid State Physics*, Chapter 22, Eqs. (22.34)–(22.42), pp. 433–437; Kittel,
*Introduction to Solid State Physics*, 8th ed., Chapter 4, Eqs. (19)–(24), pp. 96–99).

Let `M1 ≥ M2 > 0`, `K > 0` and `a > 0`, with wavevector `k` in the first Brillouin zone
`[-π/a, π/a]`. The nonnegative eigenfrequencies `ω₋(k) ≤ ω₊(k)` of the Bloch eigenvalue problem
are the acoustic and optical branches. The acoustic branch has `ω₋(0) = 0` with in-phase motion
`U = V`, exact sound speed `ω₋(k) / |k| → vs` as `k → 0` with `k ≠ 0`, and
`ω₋(±π/a) = sqrt (2 * K / M1)`. The optical branch has
`ω₊(0) = sqrt (2 * K * (1 / M1 + 1 / M2))` with `M1 * U + M2 * V = 0` and
`ω₊(±π/a) = sqrt (2 * K / M2)`. When `M1 > M2`, `(sqrt (2 * K / M1), sqrt (2 * K / M2))` holds
no normal mode at any real wavevector `k`; when `M1 = M2`, the gap closes and both branches
fold the monatomic dispersion `2 * sqrt (K / M) * |sin (k * a / 4)|` onto `[-π/a, π/a]`. -/
theorem_wanted diatomicChain_dispersion {M1 M2 K a : ℝ}
    (hM : M2 ≤ M1) (hM2 : 0 < M2) (hK : 0 < K) (ha : 0 < a) :
    (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a), ∀ ω : ℝ, 0 ≤ ω →
      ((∃ U V, IsDiatomicNormalMode M1 M2 K a k ω U V) ↔
        (ω = diatomicAcousticBranch M1 M2 K a k ∨
          ω = diatomicOpticalBranch M1 M2 K a k))) ∧
    (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
      diatomicAcousticBranch M1 M2 K a k ≤ diatomicOpticalBranch M1 M2 K a k) ∧
    (diatomicAcousticBranch M1 M2 K a 0 = 0 ∧
      ∀ U V, IsDiatomicNormalMode M1 M2 K a 0 0 U V → U = V) ∧
    Filter.Tendsto (fun k : ℝ => diatomicAcousticBranch M1 M2 K a k / |k|)
      (nhdsWithin 0 {0}ᶜ) (nhds (diatomicSoundSpeed M1 M2 K a)) ∧
    (diatomicAcousticBranch M1 M2 K a (Real.pi / a) = Real.sqrt (2 * K / M1) ∧
      diatomicAcousticBranch M1 M2 K a (-Real.pi / a) = Real.sqrt (2 * K / M1)) ∧
    (diatomicOpticalBranch M1 M2 K a 0 = Real.sqrt (2 * K * (1 / M1 + 1 / M2)) ∧
      ∀ U V, IsDiatomicNormalMode M1 M2 K a 0
        (diatomicOpticalBranch M1 M2 K a 0) U V →
        M1 * U + M2 * V = 0) ∧
    (diatomicOpticalBranch M1 M2 K a (Real.pi / a) = Real.sqrt (2 * K / M2) ∧
      diatomicOpticalBranch M1 M2 K a (-Real.pi / a) = Real.sqrt (2 * K / M2)) ∧
    (M2 < M1 →
      ∀ k : ℝ,
        ∀ ω ∈ Set.Ioo (Real.sqrt (2 * K / M1)) (Real.sqrt (2 * K / M2)),
          ¬∃ U V, IsDiatomicNormalMode M1 M2 K a k ω U V) ∧
    (M1 = M2 →
      Set.Ioo (Real.sqrt (2 * K / M1)) (Real.sqrt (2 * K / M2)) = ∅ ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        diatomicAcousticBranch M1 M2 K a k =
          2 * Real.sqrt (K / M1) * |Real.sin (k * a / 4)|) ∧
      (∀ k ∈ Set.Icc 0 (Real.pi / a),
        diatomicOpticalBranch M1 M2 K a k =
          2 * Real.sqrt (K / M1) * |Real.sin ((k - 2 * Real.pi / a) * a / 4)|) ∧
      ∀ k ∈ Set.Icc (-Real.pi / a) 0,
        diatomicOpticalBranch M1 M2 K a k =
          2 * Real.sqrt (K / M1) * |Real.sin ((k + 2 * Real.pi / a) * a / 4)|)

end WantedExt.Physics.DiatomicChainDispersion
