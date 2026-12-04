/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! # Lorentz transformations act on the celestial sphere by Möbius maps -/

open Matrix QuotientGroup

namespace WantedExt.Physics

/-- The Minkowski quadratic form on `ℝ¹˙³`, written `Fin 4 → ℝ` with `k 0 = t`,
`k 1 = x`, `k 2 = y` and `k 3 = z`: `η k = t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2`. -/
def minkowskiEta (k : Fin 4 → ℝ) : ℝ :=
  k 0 ^ 2 - k 1 ^ 2 - k 2 ^ 2 - k 3 ^ 2

/-- The Hermitian matrix `X k = !![t + z, x + y * I; x - y * I, t - z]`
associated with `k = (t, x, y, z)`; `det (X k) = η k`. -/
def hermitianOf (k : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(k 0 : ℂ) + (k 3 : ℂ), (k 1 : ℂ) + (k 2 : ℂ) * Complex.I;
     (k 1 : ℂ) - (k 2 : ℂ) * Complex.I, (k 0 : ℂ) - (k 3 : ℂ)]

/-- The spinor outer product `ξ ξ†`, with `(ξ ξ†) i j = ξ i * conj (ξ j)`. -/
def spinorOuter (ξ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ξ i * star (ξ j)

/-- Future-pointing null vectors: `η k = 0` and `t > 0`. -/
def FutureNull : Set (Fin 4 → ℝ) :=
  {k | minkowskiEta k = 0 ∧ 0 < k 0}

/-- The celestial sphere of directions: unit vectors in `ℝ³`, the `t = 1` section
of the future null cone, so each future null direction appears exactly once. -/
def DirSphere : Set (Fin 3 → ℝ) :=
  {v | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1}

/-- The direction of `k`: `(x, y, z) / t`. -/
noncomputable def dirOf (k : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun i => k i.succ / k 0

/-- Stereographic coordinate `ζ = (x + iy) / (1 - z)` of a direction: projection
from the positive `z` direction. -/
noncomputable def stereo (v : Fin 3 → ℝ) : ℂ :=
  ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) / (1 - (v 2 : ℂ))

/-- The celestial coordinate `ζ = (x + iy) / (t - z)` of `k = (t, x, y, z)`. -/
noncomputable def zetaOf (k : Fin 4 → ℝ) : ℂ :=
  ((k 1 : ℂ) + (k 2 : ℂ) * Complex.I) / ((k 0 : ℂ) - (k 3 : ℂ))

/-- Stereographic projection as a map directions `→ OnePoint ℂ`: the coordinate
`ζ` off the positive `z` direction, and `∞` there. -/
noncomputable def stereoMap (v : ↥DirSphere) : OnePoint ℂ :=
  if (v : Fin 3 → ℝ) 2 = 1 then OnePoint.infty else ↑(stereo (v : Fin 3 → ℝ))

/-- The direction map induced by a `4 × 4` matrix: lift `v` to `(1, v)`, apply
`M`, then take the direction. -/
noncomputable def dirMap (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dirOf (M *ᵥ ![1, v 0, v 1, v 2])

/-- The restricted Lorentz group `SO⁺(1, 3)`: `η`-preserving `4 × 4` matrices of
determinant `1` sending the positive time axis into itself (`Λ⁰₀ > 0`). -/
def IsRestrictedLorentz (M : Matrix.GeneralLinearGroup (Fin 4) ℝ) : Prop :=
  (∀ k : Fin 4 → ℝ,
    minkowskiEta ((M : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ k) = minkowskiEta k) ∧
    (M : Matrix (Fin 4) (Fin 4) ℝ).det = 1 ∧
    0 < (M : Matrix (Fin 4) (Fin 4) ℝ) 0 0

/-- `SU(2)` inside `SL(2, ℂ)`: `Aᴴ * A = 1`. -/
def IsSU2 (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  Matrix.conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) *
    (A : Matrix (Fin 2) (Fin 2) ℂ) = 1

/-- Positive Hermitian matrices in `SL(2, ℂ)` (pure boosts). -/
def IsPureBoost (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  Matrix.IsHermitian (A : Matrix (Fin 2) (Fin 2) ℂ) ∧
    ∀ x : Fin 2 → ℂ, x ≠ 0 →
      0 < (star x ⬝ᵥ ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)).re

/-- Orientation-preserving conformality of the Möbius map with coefficients
`a b c d`, in charts covering the whole Riemann sphere: the affine chart, the
chart at `∞` (both when the map fixes `∞` and when it sends `∞` to a finite
point), and the chart at the pole (the source point sent to `∞`). Each chart
map is holomorphic with the stated complex derivative, which is nonzero, and
its real differential is complex-linear (multiplication by that derivative),
hence a positive multiple of a rotation. The derivative values use
`a * d - b * c = 1`, so this is false for degenerate coefficients; the chart
expressions at `∞` and at the pole are the determinant-one simplifications of
`1 / f (1 / u)` and `1 / f (ζ₀ + u)`. -/
def MobiusChartsConformal (a b c d : ℂ) : Prop :=
  (∀ ζ : ℂ, c * ζ + d ≠ 0 →
    HasDerivAt (fun w => (a * w + b) / (c * w + d)) (1 / (c * ζ + d) ^ 2) ζ ∧
    1 / (c * ζ + d) ^ 2 ≠ 0 ∧
    HasFDerivAt (fun w => (a * w + b) / (c * w + d))
      (ContinuousLinearMap.mul ℝ ℂ (1 / (c * ζ + d) ^ 2)) ζ) ∧
  (c = 0 →
    HasDerivAt (fun u => (d * u) / (a + b * u)) (d / a) 0 ∧
    d / a ≠ 0 ∧
    HasFDerivAt (fun u => (d * u) / (a + b * u))
      (ContinuousLinearMap.mul ℝ ℂ (d / a)) 0) ∧
  (c ≠ 0 →
    HasDerivAt (fun u => (a + b * u) / (c + d * u)) (-1 / c ^ 2) 0 ∧
    -1 / c ^ 2 ≠ 0 ∧
    HasFDerivAt (fun u => (a + b * u) / (c + d * u))
      (ContinuousLinearMap.mul ℝ ℂ (-1 / c ^ 2)) 0) ∧
  (c ≠ 0 →
    HasDerivAt (fun u => (c * u) / (a * (u - d / c) + b)) (-c ^ 2) 0 ∧
    -c ^ 2 ≠ 0 ∧
    HasFDerivAt (fun u => (c * u) / (a * (u - d / c) + b))
      (ContinuousLinearMap.mul ℝ ℂ (-c ^ 2)) 0)

instance : (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℂ)).Normal :=
  @Subgroup.normal_of_characteristic _ _ _ Subgroup.centerCharacteristic

/-- `PSL(2, ℂ)`, as `SL(2, ℂ)` modulo its center. -/
noncomputable abbrev PSL2C :=
  Matrix.SpecialLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _

/-- Identify the future null directions of Minkowski space `ℝ¹˙³` with the
Riemann sphere through `ζ = (x + iy) / (t - z)`. Then every restricted Lorentz
transformation acts on this sphere as a Möbius transformation
`ζ ↦ (a * ζ + b) / (c * ζ + d)`, and the restricted Lorentz group `SO⁺(1, 3)`
is isomorphic to `PSL(2, ℂ)`.

More precisely: `X k` is the Hermitian matrix of `k`, with `det (X k) = η k`;
every future null `k` factors as `X k = ξ ξ†` for a spinor `ξ ≠ 0`, unique up to
a phase and well defined up to scale along each ray, with `ζ = ξ⁰ / ξ¹`;
stereographic projection is a homeomorphism from the direction sphere onto
`OnePoint ℂ`, with the usual inverse formulas; the map `X ↦ A * X * Aᴴ` for
`A ∈ SL(2, ℂ)` defines `Λ A ∈ SO⁺(1, 3)`, a homomorphism, surjective with kernel
`{±I}`, acting by the Möbius formula above (agreeing with Mathlib's `GL` action
on `OnePoint ℂ`); matrices in `SU(2)` act by rigid rotations while pure boosts
act by conformal maps that are not isometries; every restricted Lorentz
transformation acts by a Möbius map that is holomorphic with nonzero complex
derivative in the affine chart, at `∞`, and at the pole, with complex-linear
(real) differential, hence orientation-preserving conformal on the whole sphere
— and the same holds for the Möbius coefficients of every pure boost; and the
induced map `SO⁺(1, 3) → PSL(2, ℂ)` is a group isomorphism.

The celestial sphere is presented as the unit direction sphere (the `t = 1`
section of the future null cone), `ℂP¹` as `OnePoint ℂ`, and `PSL(2, ℂ)` as
`SL(2, ℂ)` modulo its center. Denominators carry explicit nonvanishing side
conditions. The Möbius derivative values use `det A = 1`.

Sources: R. Penrose and W. Rindler, _Spinors and Space-Time, Volume 1:
Two-Spinor Calculus and Relativistic Fields_, Cambridge University Press, 1984,
Chapter 1, https://doi.org/10.1017/CBO9780511564048; R. Penrose, The apparent
shape of a relativistically moving sphere, Proceedings of the Cambridge
Philosophical Society 55 (1959), 137–139,
https://doi.org/10.1017/S0305004100033776; B. Oblak, From the Lorentz group to
the celestial sphere, arXiv:1508.00920v3, Sections 2.3.2, 3 and 4.2.3,
https://arxiv.org/abs/1508.00920v3. -/
public theorem_wanted lorentz_celestial_mobius :
    (∀ k : Fin 4 → ℝ, (hermitianOf k).det = (minkowskiEta k : ℂ)) ∧
    (∀ k : Fin 4 → ℝ, Matrix.IsHermitian (hermitianOf k)) ∧
    (∀ k : Fin 4 → ℝ, k ∈ FutureNull →
      ∃ ξ : Fin 2 → ℂ, ξ ≠ 0 ∧ hermitianOf k = spinorOuter ξ) ∧
    (∀ k : Fin 4 → ℝ, ∀ ξ η : Fin 2 → ℂ, ξ ≠ 0 → η ≠ 0 →
      hermitianOf k = spinorOuter ξ → hermitianOf k = spinorOuter η →
      ∃ c : ℂ, ‖c‖ = 1 ∧ η = c • ξ) ∧
    (∀ k : Fin 4 → ℝ, k ∈ FutureNull → ∀ c : ℝ, 0 < c →
      ∀ ξ η : Fin 2 → ℂ, ξ ≠ 0 → η ≠ 0 →
      hermitianOf k = spinorOuter ξ → hermitianOf (c • k) = spinorOuter η →
      ∃ d : ℂ, η = d • ξ) ∧
    (∀ k : Fin 4 → ℝ, k ∈ FutureNull → ∀ ξ : Fin 2 → ℂ, ξ ≠ 0 →
      hermitianOf k = spinorOuter ξ → ξ 1 ≠ 0 →
      ((k 0 : ℂ) - (k 3 : ℂ)) ≠ 0 → zetaOf k = ξ 0 / ξ 1) ∧
    (∀ k : Fin 4 → ℝ, k ∈ FutureNull →
      ((k 0 : ℂ) - (k 3 : ℂ)) ≠ 0 → zetaOf k = stereo (dirOf k)) ∧
    (∀ k : Fin 4 → ℝ, k ∈ FutureNull → dirOf k ∈ DirSphere) ∧
    (∃ h : Homeomorph ↥DirSphere (OnePoint ℂ),
      (∀ v : ↥DirSphere, h v = stereoMap v) ∧
      (∀ w : ℂ,
        (↑(h.symm (↑w : OnePoint ℂ)) : Fin 3 → ℝ) 0 =
          2 * Complex.re w / (‖w‖ ^ 2 + 1)) ∧
      (∀ w : ℂ,
        (↑(h.symm (↑w : OnePoint ℂ)) : Fin 3 → ℝ) 1 =
          2 * Complex.im w / (‖w‖ ^ 2 + 1)) ∧
      (∀ w : ℂ,
        (↑(h.symm (↑w : OnePoint ℂ)) : Fin 3 → ℝ) 2 =
          (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1)) ∧
      (↑(h.symm OnePoint.infty) : Fin 3 → ℝ) 0 = 0 ∧
      (↑(h.symm OnePoint.infty) : Fin 3 → ℝ) 1 = 0 ∧
      (↑(h.symm OnePoint.infty) : Fin 3 → ℝ) 2 = 1) ∧
    (∃ S : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ),
      (∀ M : Matrix.GeneralLinearGroup (Fin 4) ℝ, M ∈ S ↔ IsRestrictedLorentz M) ∧
      ∃ Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ →
        Matrix.GeneralLinearGroup (Fin 4) ℝ,
        (∀ A, Λ A ∈ S) ∧
        Λ 1 = 1 ∧
        (∀ A B, Λ (A * B) = Λ A * Λ B) ∧
        (∀ M, M ∈ S → ∃ A, Λ A = M) ∧
        (∀ A, Λ A = 1 ↔
          (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
          (A : Matrix (Fin 2) (Fin 2) ℂ) = -1) ∧
        (∀ A k, hermitianOf ((Λ A : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ k) =
          (A : Matrix (Fin 2) (Fin 2) ℂ) * hermitianOf k *
            Matrix.conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        (∀ A k, k ∈ FutureNull →
          ((Λ A : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ k) ∈ FutureNull) ∧
        (∀ (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) k,
          k ∈ FutureNull → ((k 0 : ℂ) - (k 3 : ℂ)) ≠ 0 →
          let ζ := zetaOf k
          let a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          let b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
          let c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
          let d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
          c * ζ + d ≠ 0 →
            zetaOf (((Λ A : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ k) =
              (a * ζ + b) / (c * ζ + d)) ∧
        (∀ A v, v ∈ DirSphere →
          dirMap (Λ A : Matrix (Fin 4) (Fin 4) ℝ) v ∈ DirSphere) ∧
        (∀ A k, k ∈ FutureNull →
          ((Λ A : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ k) ∈ FutureNull →
          dirMap (Λ A : Matrix (Fin 4) (Fin 4) ℝ) (dirOf k) =
            dirOf (((Λ A : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ k)) ∧
        (∀ A v (hv : v ∈ DirSphere)
          (hm : dirMap (Λ A : Matrix (Fin 4) (Fin 4) ℝ) v ∈ DirSphere),
          stereoMap ⟨dirMap (Λ A : Matrix (Fin 4) (Fin 4) ℝ) v, hm⟩ =
            (↑A : Matrix.GeneralLinearGroup (Fin 2) ℂ) • stereoMap ⟨v, hv⟩) ∧
        (∀ M (hM : M ∈ S), ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ,
          ∃ _ : Λ A = M,
          ∀ k, k ∈ FutureNull → ((k 0 : ℂ) - (k 3 : ℂ)) ≠ 0 →
            let ζ := zetaOf k
            let a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
            let b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
            let c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
            let d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
            c * ζ + d ≠ 0 →
              zetaOf (((M : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ k) =
                (a * ζ + b) / (c * ζ + d)) ∧
        (∀ A, IsSU2 A →
          ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
            Qᵀ * Q = 1 ∧ Q.det = 1 ∧
            ∀ v, v ∈ DirSphere →
              dirMap (Λ A : Matrix (Fin 4) (Fin 4) ℝ) v = Q *ᵥ v) ∧
        (∀ A, IsPureBoost A → A ≠ 1 →
          ∃ u v : Fin 3 → ℝ, u ∈ DirSphere ∧ v ∈ DirSphere ∧
            (dirMap (Λ A : Matrix (Fin 4) (Fin 4) ℝ) u ⬝ᵥ
              dirMap (Λ A : Matrix (Fin 4) (Fin 4) ℝ) v) ≠ (u ⬝ᵥ v)) ∧
        (∀ M (_ : M ∈ S), ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ,
          ∃ _ : Λ A = M,
          let a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          let b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
          let c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
          let d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
          MobiusChartsConformal a b c d) ∧
        (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, IsPureBoost A → A ≠ 1 →
          let a := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          let b := (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
          let c := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0
          let d := (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1
          MobiusChartsConformal a b c d) ∧
        ∃ e : S ≃* PSL2C,
          ∀ A (hA : Λ A ∈ S), e ⟨Λ A, hA⟩ = QuotientGroup.mk A)

end WantedExt.Physics
