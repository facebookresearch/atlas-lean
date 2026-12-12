/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Projectivization.Subspace

/-! # Twistor space and the incidence relation -/

open Matrix

namespace WantedExt.Physics

/-- The cross pairing of twistors `Z = (ωᴬ, π_{A'})` and `W = (ηᴬ, ρ_{A'})`,
`⟨Z, W⟩ = ωᴬ ρ̄_A + π_{A'} η̄^{A'}` (complex conjugation exchanging primed and
unprimed indices of the same value); it is linear in `Z` and conjugate linear in `W`. -/
public noncomputable def twistorPairing (Z W : Fin 4 → ℂ) : ℂ :=
  ∑ A : Fin 2, (Z (Fin.castAdd 2 A) * star (W (Fin.natAdd 2 A)) +
    Z (Fin.natAdd 2 A) * star (W (Fin.castAdd 2 A)))

/-- The matrix of the cross pairing in the ordered twistor coordinates
`(ω⁰, ω¹, π₀', π₁')`. -/
public def twistorFormMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- A complexified Minkowski point `x` is incident with a twistor `Z` when
`ωᴬ = i ∑ A', xᴬᴬ′ π_{A'}`. Both spinor indices range over `0, 1`. -/
public def twistorIncident (x : Matrix (Fin 2) (Fin 2) ℂ) (Z : Fin 4 → ℂ) : Prop :=
  ∀ A, Z (Fin.castAdd 2 A) = Complex.I * ∑ A', x A A' * Z (Fin.natAdd 2 A')

/-- Projective twistor space `ℙ(ℂ⁴) = ℂP³`: nonzero twistors modulo nonzero
complex scalar multiplication, using Mathlib's projectivization. -/
public abbrev TwistorProjectiveSpace := Projectivization ℂ (Fin 4 → ℂ)

/-- Incidence with a projective twistor, evaluated at a chosen nonzero representative. -/
public noncomputable def twistorProjectiveIncident
    (x : Matrix (Fin 2) (Fin 2) ℂ) (p : TwistorProjectiveSpace) : Prop :=
  twistorIncident x p.rep

/-- The positive locus `ℙ𝕋⁺`, evaluated at a chosen nonzero representative. -/
public noncomputable def twistorProjectivePositive : Set TwistorProjectiveSpace :=
  {p | 0 < (twistorPairing p.rep p.rep).re}

/-- The null locus `ℙ𝕹`, evaluated at a chosen nonzero representative. -/
public noncomputable def twistorProjectiveNull : Set TwistorProjectiveSpace :=
  {p | (twistorPairing p.rep p.rep).re = 0}

/-- The negative locus `ℙ𝕋⁻`, evaluated at a chosen nonzero representative. -/
public noncomputable def twistorProjectiveNegative : Set TwistorProjectiveSpace :=
  {p | (twistorPairing p.rep p.rep).re < 0}

/-- The omega coordinate subspace of twistor space, defined by `π_{A'} = 0`. -/
public def twistorInfinitySubspace : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {Z | ∀ A' : Fin 2, Z (Fin.natAdd 2 A') = 0}
  zero_mem' := by simp
  add_mem' := by
    intro Z W hZ hW A'
    simp only [Pi.add_apply, hZ A', hW A', add_zero]
  smul_mem' := by
    intro c Z hZ A'
    simp only [Pi.smul_apply, smul_eq_mul, hZ A', mul_zero]

/-- The line at infinity `I` is the projectivization of the omega coordinate subspace. -/
public noncomputable def twistorProjectiveInfinity : Set TwistorProjectiveSpace :=
  twistorInfinitySubspace.projectivization

/-- The real Minkowski points `𝕄 ⊂ ℂM` are the Hermitian complex `2 × 2` matrices. -/
public def twistorRealMinkowski : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {x | x.IsHermitian}

/-- The spinor coordinate matrix `(1/√2) [[t + z, x + iy], [x − iy, t − z]]`
for real `t, x, y, z`. -/
public noncomputable def twistorMinkowskiCoordinates (t x y z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    !![(t : ℂ) + z, (x : ℂ) + Complex.I * y;
       (x : ℂ) - Complex.I * y, (t : ℂ) - z]

/-- Two complexified Minkowski points are null separated when `det (x - y) = 0`. -/
public noncomputable def twistorNullSeparated
    (x y : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (x - y).det = 0

/-- Twistor space is `ℂ⁴`, with coordinates `(ω⁰, ω¹, π₀', π₁')`. Its cross pairing has
Hermitian matrix `twistorFormMatrix`, is of bidegree `(1, 1)`, and on the diagonal equals
`Σ(Z) = 2 Re(∑ A, ωᴬ π̄_A)`. In particular, `Σ` is real and has signature `(2, 2)`,
expressed by an invertible complex change of coordinates to `diag(1, 1, -1, -1)`.

Incidence is `ωᴬ = i ∑ A', xᴬᴬ′ π_{A'}` and is invariant under nonzero complex rescaling.
Thus it descends to complexified Minkowski space times `ℙ𝕋 = ℙ(ℂ⁴) = ℂP³`.
The identity `Σ(cZ) = normSq(c) Σ(Z)`, with positive multiplier for `c ≠ 0`, makes
its sign independent of the nonzero representative. The positive, null and negative
projective loci exhaust `ℙ𝕋` and are pairwise disjoint. The line at infinity is `π = 0`,
the projectivization of the two-dimensional omega subspace, hence a copy of `ℂP¹`.
All projective representative formulas require `Z ≠ 0`.

For real `t, x, y, z`, the spinor coordinate matrix is Hermitian and twice its determinant
is `t² - x² - y² - z²`. Null separation is the convention in `twistorNullSeparated`.

Sources: R. Penrose, "Twistor algebra", J. Math. Phys. 8 (1967), 345–366,
https://doi.org/10.1063/1.1705200; R. Penrose and W. Rindler, *Spinors and Space-Time,
Volume 2* (1986), Chapter 6, https://doi.org/10.1017/CBO9780511524486;
S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd ed. (1994),
https://doi.org/10.1017/CBO9780511624018; M. Atiyah, M. Dunajski and L. J. Mason,
"Twistor theory at fifty" (2017), Section 2.1, eq. (2.7),
https://doi.org/10.1098/rspa.2017.0530; M. Dunajski, "Twistor theory and differential
equations" (2009), eq. (1.4), https://doi.org/10.1088/1751-8113/42/40/404004. -/
public theorem_wanted twistor_space_and_incidence :
    twistorFormMatrix.IsHermitian ∧
    (∀ Z W : Fin 4 → ℂ,
      twistorPairing Z W = Z ⬝ᵥ (twistorFormMatrix *ᵥ star W)) ∧
    (∀ (a b : ℂ) (Z W : Fin 4 → ℂ),
      twistorPairing (a • Z) (b • W) = a * star b * twistorPairing Z W) ∧
    (∀ Z : Fin 4 → ℂ,
      twistorPairing Z Z = 2 *
        (((∑ A : Fin 2, Z (Fin.castAdd 2 A) * star (Z (Fin.natAdd 2 A))).re : ℝ) : ℂ) ∧
      (twistorPairing Z Z).im = 0) ∧
    (∃ P : Matrix (Fin 4) (Fin 4) ℂ,
      IsUnit P.det ∧
      P.conjTranspose * twistorFormMatrix * P = diagonal ![(1 : ℂ), 1, -1, -1]) ∧
    (∀ (c : ℂ) (Z : Fin 4 → ℂ),
      twistorPairing (c • Z) (c • Z) = (Complex.normSq c : ℂ) * twistorPairing Z Z) ∧
    (∀ (c : ℂ), c ≠ 0 → ∀ Z : Fin 4 → ℂ,
      0 < Complex.normSq c ∧
      (0 < (twistorPairing (c • Z) (c • Z)).re ↔ 0 < (twistorPairing Z Z).re) ∧
      ((twistorPairing (c • Z) (c • Z)).re = 0 ↔ (twistorPairing Z Z).re = 0) ∧
      ((twistorPairing (c • Z) (c • Z)).re < 0 ↔ (twistorPairing Z Z).re < 0)) ∧
    (∀ (x : Matrix (Fin 2) (Fin 2) ℂ) (Z : Fin 4 → ℂ) (c : ℂ),
      c ≠ 0 → (twistorIncident x (c • Z) ↔ twistorIncident x Z)) ∧
    (∀ (x : Matrix (Fin 2) (Fin 2) ℂ) (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
      twistorProjectiveIncident x (Projectivization.mk ℂ Z hZ) ↔
        ∀ A, Z (Fin.castAdd 2 A) =
          Complex.I * ∑ A', x A A' * Z (Fin.natAdd 2 A')) ∧
    (∀ (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
      (Projectivization.mk ℂ Z hZ ∈ twistorProjectivePositive ↔
        0 < (twistorPairing Z Z).re) ∧
      (Projectivization.mk ℂ Z hZ ∈ twistorProjectiveNull ↔
        (twistorPairing Z Z).re = 0) ∧
      (Projectivization.mk ℂ Z hZ ∈ twistorProjectiveNegative ↔
        (twistorPairing Z Z).re < 0)) ∧
    (twistorProjectivePositive ∪ twistorProjectiveNull ∪ twistorProjectiveNegative =
      Set.univ ∧
      Disjoint twistorProjectivePositive twistorProjectiveNull ∧
      Disjoint twistorProjectivePositive twistorProjectiveNegative ∧
      Disjoint twistorProjectiveNull twistorProjectiveNegative) ∧
    (Module.finrank ℂ twistorInfinitySubspace = 2 ∧
      Nonempty (twistorProjectiveInfinity ≃ Projectivization ℂ (Fin 2 → ℂ)) ∧
      ∀ (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
        Projectivization.mk ℂ Z hZ ∈ twistorProjectiveInfinity ↔
          ∀ A' : Fin 2, Z (Fin.natAdd 2 A') = 0) ∧
    ∀ t x y z : ℝ,
      twistorMinkowskiCoordinates t x y z ∈ twistorRealMinkowski ∧
      ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) =
        2 * (twistorMinkowskiCoordinates t x y z).det

end WantedExt.Physics
