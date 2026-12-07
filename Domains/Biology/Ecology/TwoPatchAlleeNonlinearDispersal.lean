/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-!
# Equilibria of the two-patch Allee model with nonlinear dispersal

A population occupies two patches, with density `u` in a patch with an Allee effect and density
`v` in a logistic patch, coupled by the nonlinear dispersal terms `δ u (v - u)` and `δ v (u - v)`.
In nondimensional form (Xia, Chen, Srivastava and Parshad, system (1.2)),

`u' = u (u / (m + u) - e - h u) + δ u (v - u)`, `v' = s v (1 - v) + δ v (u - v)`,

with `0 < e < 1` and `m, h, δ, s > 0`. With `B = s δ / (s + δ)`, the positive equilibria lie on the
line `v = (s + δ u) / (s + δ)`, where `u' = 0` reduces to the quadratic equation

`Q_m(u) = (h + B) u² + (m (h + B) + e - 1 - B) u + m (e - B) = 0`.

## Main definitions

* `uDot`, `vDot` and `field`: the two right-hand sides and the planar vector field.
* `dispersalGain s δ = s δ / (s + δ)`: the constant `B`.
* `positiveEquilibria`: the zeros of `field` with both coordinates positive.
* `jacobian`: the matrix `J(u, v)` of partial derivatives of `field`.

## Main results

`equilibria_saddleNode`, for `0 < e < 1` and `h, δ, s > 0`, states:

* *Equilibria*: `(0, 0)` and `(0, s / (s + δ))` are equilibria for every `m`; for `m > 0` the
  positive equilibria are the points `(u, (s + δ u) / (s + δ))` with `u > 0` and `Q_m(u) = 0`.
* *Counts*: exactly one positive equilibrium for `e < B`; for `e = B`, exactly one when
  `m < 1 / (h + B)` and none when `m ≥ 1 / (h + B)`; for `B < e`, with
  `m⋆ = (1 - √(e - B))² / (h + B) > 0`, exactly two for `0 < m < m⋆`, exactly one for `m = m⋆`,
  where `Q_{m⋆}` has a positive double root `u₃`, and none for `m > m⋆`.
* *Saddle-node at `m⋆`*: for `0 < m < m⋆` the trace–determinant type of `J` is a saddle at one
  positive equilibrium and a stable node at the other, and both tend to
  `E₃ = (u₃, (s + δ u₃) / (s + δ))` as `m` increases to `m⋆`. At `m = m⋆`, `J(E₃)` has
  determinant `0` and negative trace, right null vector `(s + δ, δ)` and left null vector
  `(s + δ u₃, δ u₃) = w`; the derivative in `m` of `w · field(E₃)` and the derivative at `t = 0`
  of `w · J(E₃ + t (s + δ, δ)) (s + δ, δ)` are both nonzero.
* *Linearization*: for `m > 0` and `u ≥ 0`, `J(u, v)` is the Fréchet derivative of `field` at
  `(u, v)`; the type of `J(0, 0)` is a saddle; `(0, s / (s + δ))` is locally exponentially stable
  for `B < e` (and `m > 0`), and the type of `J` there is a saddle for `e < B`.

## Implementation notes

Linear types are `MathlibExt.Biology.Dynamics.PlanarStability.linearType` of the trace and
determinant of `J`. Local exponential stability is
`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`, obtained from a Hurwitz Jacobian by
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`; like that
notion, it is relative to forward solutions and asserts no existence of solutions.

On the line `v = (s + δ u) / (s + δ)`, `u' (m + u) = -u Q_m(u)`. At a positive root `r` of `Q_m`
the determinant of `J` is `r (s + δ r) Q_m'(r) / (m + r)`, its `(1, 1)` entry is `-(s + δ r)`, and
its off-diagonal product is positive, so its type follows the sign of `Q_m'(r)`, which is `-√Δ`
at the smaller root and `√Δ` at the larger one, `Δ` being the discriminant of `Q_m`. With
`t = √(e - B)`, `Δ = ((h + B) m - (1 - t)²) ((h + B) m - (1 + t)²)`, which gives the counts.

The source's Theorem 2.3 states that `E₀ = (0, 0)` "is always a saddle" and that
`E_v = (0, s / (s + δ))` "is locally stable" for `B < e < 1` and "is a saddle" for `e < B`; the
theorem states the trace–determinant types and local exponential stability. Its Theorem 2.8
states that a "saddle-node bifurcation arises at" `E₃` "when `B < e < 1`, `m = m⋆`", and its proof
applies Sotomayor's theorem: `J(E₃)` has a simple zero eigenvalue with eigenvectors `α` of
`J(E₃)` and `β` of its transpose, `βᵀ F_m ≠ 0` and `βᵀ D²F(α, α) ≠ 0`, where `F_m` is the
derivative of the field in `m`. The theorem states these conditions, with `D²F(E₃)(α, α)` as the
derivative at `t = 0` of `t ↦ J(E₃ + t α) α`, together with the equilibrium structure on either
side of `m⋆`; it does not formalize Sotomayor's theorem. The source evaluates `βᵀ D²F(α, α)` as
`-√(e - B) (h + B)` for `α = (1, δ / (s + δ))` and `β = (1, δ u₃ / (s + δ u₃))`; for these
vectors the value is `-2 √(e - B) (h + B)`. Either way it is nonzero.

The source's comparison of nonlinear with linear dispersal, and its results on the equilibria on
the `u` axis, on global stability and on the reaction–diffusion system, are not stated here.

## References

* Y. Xia, L. Chen, V. Srivastava and R. D. Parshad, *Stability and bifurcation analysis of a
  two-patch model with the Allee effect and dispersal*, Mathematical Biosciences and Engineering
  20 (2023), 19781–19807; arXiv:2310.10558v1 (numbering as there, the version read),
  Sections 2.1 and 2.2.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix
open MathlibExt.Biology.Dynamics.PlanarStability MathlibExt.Analysis.ODE

namespace Domains.Biology.Ecology.TwoPatchAlleeNonlinearDispersal

/-- **Two-patch Allee model: right-hand side in the Allee patch.** For all real `m`, `e`, `h`, `δ`,
`u`, `v`, `uDot m e h δ u v = u (u / (m + u) - e - h u) + δ u (v - u)`, with a quotient by zero
read as `0`.

Source: introduced here, for the right-hand side of `du/dt` in system (1.2) of Y. Xia, L. Chen,
V. Srivastava and R. D. Parshad, Mathematical Biosciences and Engineering 20 (2023), 19781–19807
(numbering as in arXiv:2310.10558v1, the version read), Section 2.1, which is stated there for
`0 < e < 1`, positive `m`, `h`, `δ` and nonnegative initial values. -/
def uDot (m e h δ u v : ℝ) : ℝ := u * (u / (m + u) - e - h * u) + δ * u * (v - u)

/-- **Two-patch Allee model: right-hand side in the logistic patch.** For all real `s`, `δ`, `u`,
`v`, `vDot s δ u v = s v (1 - v) + δ v (u - v)`.

Source: introduced here, for the right-hand side of `dv/dt` in system (1.2) of Y. Xia, L. Chen,
V. Srivastava and R. D. Parshad, Mathematical Biosciences and Engineering 20 (2023), 19781–19807
(numbering as in arXiv:2310.10558v1, the version read), Section 2.1, which is stated there for
positive `s`, `δ` and nonnegative initial values. -/
def vDot (s δ u v : ℝ) : ℝ := s * v * (1 - v) + δ * v * (u - v)

/-- **Two-patch Allee model: planar vector field.** For all real `m`, `e`, `h`, `δ`, `s` and
`z : Fin 2 → ℝ`, `field m e h δ s z = (uDot m e h δ (z 0) (z 1), vDot s δ (z 0) (z 1))`.

Source: introduced here, for system (1.2) of Y. Xia, L. Chen, V. Srivastava and R. D. Parshad,
Mathematical Biosciences and Engineering 20 (2023), 19781–19807 (numbering as in arXiv:2310.10558v1,
the version read), Section 2.1, which is stated there for `0 < e < 1`, positive `m`, `h`, `δ`, `s`
and nonnegative initial values. -/
def field (m e h δ s : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![uDot m e h δ (z 0) (z 1), vDot s δ (z 0) (z 1)]

/-- **Two-patch Allee model: the constant `B`.** For all real `s`, `δ`,
`dispersalGain s δ = s δ / (s + δ)`, with a quotient by zero read as `0`.

Source: introduced here, for the constant `B` of Y. Xia, L. Chen, V. Srivastava and R. D. Parshad,
Mathematical Biosciences and Engineering 20 (2023), 19781–19807 (numbering as in arXiv:2310.10558v1,
the version read), Section 2.1, part (iii), which is defined there for positive `s` and `δ`. -/
def dispersalGain (s δ : ℝ) : ℝ := s * δ / (s + δ)

/-- **Two-patch Allee model: positive equilibria.** For all real `m`, `e`, `h`, `δ`, `s`,
`positiveEquilibria m e h δ s` is the set of `z : Fin 2 → ℝ` with `0 < z 0`, `0 < z 1` and
`field m e h δ s z = 0`.

Source: introduced here, for the positive equilibria of system (1.2) of Y. Xia, L. Chen,
V. Srivastava and R. D. Parshad, Mathematical Biosciences and Engineering 20 (2023), 19781–19807
(numbering as in arXiv:2310.10558v1, the version read), Section 2.1, part (iii), which are
considered there for `0 < e < 1` and positive `m`, `h`, `δ`, `s`. -/
def positiveEquilibria (m e h δ s : ℝ) : Set (Fin 2 → ℝ) :=
  {z | 0 < z 0 ∧ 0 < z 1 ∧ field m e h δ s z = 0}

/-- **Two-patch Allee model: the matrix `J(u, v)`.** For all real `m`, `e`, `h`, `δ`, `s`, `u`,
`v`, `jacobian m e h δ s u v` is the matrix with rows
`((2 m + u) u / (m + u)² - 2 (h + δ) u - e + δ v, δ u)` and `(δ v, s - 2 (s + δ) v + δ u)`, with a
quotient by zero read as `0`.

Source: introduced here, for the Jacobian matrix (2.4) of system (1.2) of Y. Xia, L. Chen,
V. Srivastava and R. D. Parshad, Mathematical Biosciences and Engineering 20 (2023), 19781–19807
(numbering as in arXiv:2310.10558v1, the version read), Section 2.1, which is stated there for
`0 < e < 1` and positive `m`, `h`, `δ`, `s`. -/
def jacobian (m e h δ s u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 * m + u) * u / (m + u) ^ 2 - 2 * (h + δ) * u - e + δ * v, δ * u;
    δ * v, s - 2 * (s + δ) * v + δ * u]

/-! ### Positive roots of a real quadratic -/

section Quadratic

-- The positive roots of `a u² + b u + c`.
private def posRoots (a b c : ℝ) : Set ℝ := {u | 0 < u ∧ a * u ^ 2 + b * u + c = 0}

-- The quadratic formula with the square root of a nonnegative discriminant.
private lemma quad_iff {a b c : ℝ} (ha : 0 < a) (hD : 0 ≤ b ^ 2 - 4 * a * c) (u : ℝ) :
    a * u ^ 2 + b * u + c = 0 ↔
      u = (-b + √(b ^ 2 - 4 * a * c)) / (2 * a) ∨ u = (-b - √(b ^ 2 - 4 * a * c)) / (2 * a) := by
  have h := quadratic_eq_zero_iff (K := ℝ) ha.ne' (s := √(b ^ 2 - 4 * a * c))
    (by rw [discrim, Real.mul_self_sqrt hD]) u
  rw [← h, sq]

-- A negative constant term gives exactly one positive root.
private lemma posRoots_of_neg {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    posRoots a b c = {(-b + √(b ^ 2 - 4 * a * c)) / (2 * a)} := by
  have hD : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  have hD0 : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b]
  have hsq : |b| < √(b ^ 2 - 4 * a * c) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hD
  have h2a : 0 < 2 * a := by positivity
  ext u
  simp only [posRoots, mem_ofPred_eq, mem_singleton_iff]
  rw [quad_iff ha hD0]
  constructor
  · rintro ⟨hu, hr | hr⟩
    · exact hr
    · exfalso
      have hneg : -b - √(b ^ 2 - 4 * a * c) < 0 := by linarith [neg_abs_le b]
      rw [hr] at hu
      linarith [div_neg_of_neg_of_pos hneg h2a]
  · rintro rfl
    exact ⟨div_pos (by linarith [le_abs_self b]) h2a, Or.inl rfl⟩

-- A zero constant term and a negative linear coefficient give exactly one positive root.
private lemma posRoots_zero_of_neg {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    posRoots a b 0 = {-b / a} := by
  ext u
  simp only [posRoots, mem_ofPred_eq, mem_singleton_iff, add_zero]
  constructor
  · rintro ⟨hu, hr⟩
    have h' : u * (a * u + b) = 0 := by linear_combination hr
    have h1 := (mul_eq_zero.1 h').resolve_left hu.ne'
    field_simp
    linear_combination h1
  · rintro rfl
    refine ⟨div_pos (by linarith) ha, ?_⟩
    field_simp
    ring

-- A zero constant term and a nonnegative linear coefficient give no positive root.
private lemma posRoots_zero_of_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    posRoots a b 0 = ∅ := by
  ext u
  simp only [posRoots, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, add_zero]
  intro hu hr
  nlinarith [mul_pos ha (pow_pos hu 2), mul_nonneg hb hu.le]

-- Positive constant term, negative linear coefficient, positive discriminant: two roots.
private lemma posRoots_two {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : b < 0)
    (hD : 0 < b ^ 2 - 4 * a * c) :
    posRoots a b c = {(-b - √(b ^ 2 - 4 * a * c)) / (2 * a),
      (-b + √(b ^ 2 - 4 * a * c)) / (2 * a)} := by
  have hlt : √(b ^ 2 - 4 * a * c) < -b := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith [mul_pos ha hc]
  have hpos : 0 < √(b ^ 2 - 4 * a * c) := Real.sqrt_pos.2 hD
  have h2a : 0 < 2 * a := by positivity
  ext u
  simp only [posRoots, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  rw [quad_iff ha hD.le]
  constructor
  · rintro ⟨-, hr | hr⟩
    · exact Or.inr hr
    · exact Or.inl hr
  · rintro (rfl | rfl)
    · exact ⟨div_pos (by linarith) h2a, Or.inr rfl⟩
    · exact ⟨div_pos (by linarith) h2a, Or.inl rfl⟩

-- Negative linear coefficient and zero discriminant: one (double) positive root.
private lemma posRoots_double {a b c : ℝ} (ha : 0 < a) (hb : b < 0)
    (hD : b ^ 2 - 4 * a * c = 0) :
    posRoots a b c = {-b / (2 * a)} := by
  ext u
  simp only [posRoots, mem_ofPred_eq, mem_singleton_iff]
  rw [quad_iff ha hD.ge, hD, Real.sqrt_zero, add_zero, sub_zero, or_self]
  constructor
  · exact fun hu => hu.2
  · rintro rfl
    exact ⟨div_pos (by linarith) (by positivity), rfl⟩

-- A negative discriminant gives no root.
private lemma posRoots_empty_of_disc_neg {a b c : ℝ} (hD : b ^ 2 - 4 * a * c < 0) :
    posRoots a b c = ∅ := by
  ext u
  simp only [posRoots, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro _ hr
  have hsq : (2 * a * u + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination (4 * a) * hr
  nlinarith [sq_nonneg (2 * a * u + b)]

-- Positive constant term and nonnegative linear coefficient: no positive root.
private lemma posRoots_empty_of_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) :
    posRoots a b c = ∅ := by
  ext u
  simp only [posRoots, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hu hr
  nlinarith [mul_pos ha (pow_pos hu 2), mul_nonneg hb hu.le]

end Quadratic

/-! ### Equilibria -/

section Equilibria

variable {m e h δ s : ℝ}

-- The point of the line `v = (s + δ u) / (s + δ)` above `u`.
private def onLine (s δ u : ℝ) : Fin 2 → ℝ := ![u, (s + δ * u) / (s + δ)]

private lemma onLine_injective (s δ : ℝ) : Function.Injective (onLine s δ) := by
  intro u u' huu
  simpa [onLine] using congrFun huu 0

private lemma dispersalGain_pos (hs : 0 < s) (hδ : 0 < δ) : 0 < dispersalGain s δ := by
  unfold dispersalGain; positivity

private lemma dispersalGain_lt (hs : 0 < s) (hδ : 0 < δ) : dispersalGain s δ < δ := by
  unfold dispersalGain
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hδ hδ]

private lemma field_eq_zero_iff (z : Fin 2 → ℝ) :
    field m e h δ s z = 0 ↔ uDot m e h δ (z 0) (z 1) = 0 ∧ vDot s δ (z 0) (z 1) = 0 := by
  constructor
  · intro hz
    exact ⟨by simpa [field] using congrFun hz 0, by simpa [field] using congrFun hz 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa [field] using h0
    · simpa [field] using h1

private lemma vDot_eq_zero_iff (hs : 0 < s) (hδ : 0 < δ) {u v : ℝ} (hv : v ≠ 0) :
    vDot s δ u v = 0 ↔ v = (s + δ * u) / (s + δ) := by
  have hsd : s + δ ≠ 0 := by positivity
  rw [eq_div_iff hsd]
  constructor
  · intro h0
    have h1 : v * (s + δ * u - v * (s + δ)) = 0 := by rw [vDot] at h0; linear_combination h0
    have h2 := (mul_eq_zero.1 h1).resolve_left hv
    linarith
  · intro h1
    rw [vDot]
    linear_combination (-v) * h1

-- On the line `v = (s + δ u) / (s + δ)`, `uDot · (m + u) = -u Q(u)`.
private lemma uDot_line (hs : 0 < s) (hδ : 0 < δ) {u : ℝ} (hmu : m + u ≠ 0) :
    uDot m e h δ u ((s + δ * u) / (s + δ)) * (m + u) =
      -(u * ((h + dispersalGain s δ) * u ^ 2 +
        (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * u +
          m * (e - dispersalGain s δ))) := by
  have hsd : s + δ ≠ 0 := by positivity
  rw [uDot, dispersalGain]
  field_simp
  ring

private lemma uDot_line_eq_zero_iff (hm : 0 < m) (hs : 0 < s) (hδ : 0 < δ) {u : ℝ}
    (hu : 0 < u) :
    uDot m e h δ u ((s + δ * u) / (s + δ)) = 0 ↔
      (h + dispersalGain s δ) * u ^ 2 +
        (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * u +
          m * (e - dispersalGain s δ) = 0 := by
  have hmu : m + u ≠ 0 := by positivity
  have key := uDot_line (e := e) (h := h) hs hδ hmu
  constructor
  · intro h0
    rw [h0, zero_mul] at key
    exact (mul_eq_zero.1 (neg_eq_zero.1 key.symm)).resolve_left hu.ne'
  · intro hQ
    rw [hQ, mul_zero, neg_zero] at key
    exact (mul_eq_zero.1 key).resolve_right hmu

private lemma mem_positiveEquilibria_iff (hm : 0 < m) (hs : 0 < s) (hδ : 0 < δ)
    (z : Fin 2 → ℝ) :
    z ∈ positiveEquilibria m e h δ s ↔
      0 < z 0 ∧ z 1 = (s + δ * z 0) / (s + δ) ∧
        (h + dispersalGain s δ) * z 0 ^ 2 +
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * z 0 +
            m * (e - dispersalGain s δ) = 0 := by
  simp only [positiveEquilibria, mem_ofPred_eq, field_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1, hu, hv⟩
    have hv' := (vDot_eq_zero_iff hs hδ h1.ne').1 hv
    refine ⟨h0, hv', ?_⟩
    rw [hv'] at hu
    exact (uDot_line_eq_zero_iff hm hs hδ h0).1 hu
  · rintro ⟨h0, hv, hQ⟩
    have h1 : 0 < z 1 := by rw [hv]; positivity
    refine ⟨h0, h1, ?_, (vDot_eq_zero_iff hs hδ h1.ne').2 hv⟩
    rw [hv]
    exact (uDot_line_eq_zero_iff hm hs hδ h0).2 hQ

private lemma positiveEquilibria_eq_image (hm : 0 < m) (hs : 0 < s) (hδ : 0 < δ) :
    positiveEquilibria m e h δ s = onLine s δ ''
      posRoots (h + dispersalGain s δ)
        (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ)
        (m * (e - dispersalGain s δ)) := by
  ext z
  rw [mem_positiveEquilibria_iff hm hs hδ, mem_image]
  constructor
  · rintro ⟨h0, hv, hQ⟩
    refine ⟨z 0, ⟨h0, hQ⟩, ?_⟩
    funext i
    fin_cases i
    · simp [onLine]
    · simp [onLine, hv]
  · rintro ⟨u, ⟨hu, hQ⟩, rfl⟩
    exact ⟨by simpa [onLine] using hu, by simp [onLine], by simpa [onLine] using hQ⟩

private lemma encard_positiveEquilibria (hm : 0 < m) (hs : 0 < s) (hδ : 0 < δ) :
    (positiveEquilibria m e h δ s).encard =
      (posRoots (h + dispersalGain s δ)
        (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ)
        (m * (e - dispersalGain s δ))).encard := by
  rw [positiveEquilibria_eq_image hm hs hδ, (onLine_injective s δ).injOn.encard_image]

end Equilibria

/-! ### The family of quadratics for `B < e < 1` -/

section Family

-- The discriminant of `a u² + (m a + e - 1 - B) u + m (e - B)`, factored with `t² = e - B`.
private lemma disc_factor {a e B t m : ℝ} (ht2 : t ^ 2 = e - B) :
    (m * a + e - 1 - B) ^ 2 - 4 * a * (m * (e - B)) =
      (m * a - (1 - t) ^ 2) * (m * a - (1 + t) ^ 2) := by
  linear_combination (-(e - B + t ^ 2 - 2 - 2 * m * a)) * ht2

private lemma posRoots_below {a e B t m : ℝ} (ha : 0 < a) (ht2 : t ^ 2 = e - B) (ht0 : 0 < t)
    (ht1 : t < 1) (hm : 0 < m) (hlt : m * a < (1 - t) ^ 2) :
    posRoots a (m * a + e - 1 - B) (m * (e - B)) =
      {(-(m * a + e - 1 - B) - √((m * a + e - 1 - B) ^ 2 - 4 * a * (m * (e - B)))) / (2 * a),
        (-(m * a + e - 1 - B) + √((m * a + e - 1 - B) ^ 2 - 4 * a * (m * (e - B)))) /
          (2 * a)} := by
  have hc : 0 < m * (e - B) := mul_pos hm (by nlinarith)
  have hb : m * a + e - 1 - B < 0 := by nlinarith [mul_pos ht0 (sub_pos.2 ht1)]
  have hD : 0 < (m * a + e - 1 - B) ^ 2 - 4 * a * (m * (e - B)) := by
    rw [disc_factor ht2]
    exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
  exact posRoots_two ha hc hb hD

private lemma coef_at {a e B t : ℝ} (ha : 0 < a) (ht2 : t ^ 2 = e - B) :
    (1 - t) ^ 2 / a * a + e - 1 - B = -(2 * t * (1 - t)) := by
  rw [div_mul_cancel₀ _ ha.ne']
  linear_combination (-1 : ℝ) * ht2

private lemma disc_at {a e B t : ℝ} (ha : 0 < a) (ht2 : t ^ 2 = e - B) :
    ((1 - t) ^ 2 / a * a + e - 1 - B) ^ 2 - 4 * a * ((1 - t) ^ 2 / a * (e - B)) = 0 := by
  rw [disc_factor ht2, div_mul_cancel₀ _ ha.ne', sub_self, zero_mul]

private lemma posRoots_at {a e B t : ℝ} (ha : 0 < a) (ht2 : t ^ 2 = e - B) (ht0 : 0 < t)
    (ht1 : t < 1) :
    posRoots a ((1 - t) ^ 2 / a * a + e - 1 - B) ((1 - t) ^ 2 / a * (e - B)) =
      {t * (1 - t) / a} := by
  have hb : (1 - t) ^ 2 / a * a + e - 1 - B < 0 := by
    rw [coef_at ha ht2]; nlinarith [mul_pos ht0 (sub_pos.2 ht1)]
  rw [posRoots_double ha hb (disc_at ha ht2), coef_at ha ht2]
  congr 1
  field_simp

private lemma posRoots_above {a e B t m : ℝ} (ha : 0 < a) (ht2 : t ^ 2 = e - B) (ht0 : 0 < t)
    (hm : 0 < m) (hgt : (1 - t) ^ 2 < m * a) :
    posRoots a (m * a + e - 1 - B) (m * (e - B)) = ∅ := by
  rcases lt_or_ge (m * a + e - 1 - B) 0 with hb | hb
  · apply posRoots_empty_of_disc_neg
    rw [disc_factor ht2]
    exact mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  · exact posRoots_empty_of_nonneg ha hb (mul_pos hm (by nlinarith))

end Family

/-! ### Linearization -/

section Linearization

variable {m e h δ s : ℝ}

private lemma hasFDerivAt_field (m e h δ s u v : ℝ) (hmu : m + u ≠ 0) :
    HasFDerivAt (field m e h δ s)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian m e h δ s u v))) ![u, v] := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![u, v] : Fin 2 → ℝ)
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![u, v] : Fin 2 → ℝ)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun z : Fin 2 → ℝ => uDot m e h δ (z 0) (z 1)) _ _
    simp only [uDot, div_eq_mul_inv]
    have hden : HasFDerivAt (fun z : Fin 2 → ℝ => m + z 0) _ (![u, v] : Fin 2 → ℝ) :=
      hX.const_add m
    have hinv : HasFDerivAt (fun z : Fin 2 → ℝ => (m + z 0)⁻¹) _ (![u, v] : Fin 2 → ℝ) :=
      (hasDerivAt_inv (x := m + u) hmu).comp_hasFDerivAt (![u, v] : Fin 2 → ℝ) hden
    refine ((hX.fun_mul (((hX.fun_mul hinv).sub_const e).fun_sub (hX.const_mul h))).fun_add
      ((hX.const_mul δ).fun_mul (hY.fun_sub hX))).congr_fderiv ?_
    ext w
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jacobian]
    field_simp
    ring
  · change HasFDerivAt (fun z : Fin 2 → ℝ => vDot s δ (z 0) (z 1)) _ _
    simp only [vDot]
    refine (((hY.const_mul s).fun_mul (hY.const_sub 1)).fun_add
      ((hY.const_mul δ).fun_mul (hX.fun_sub hY))).congr_fderiv ?_
    ext w
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jacobian]
    ring

private lemma field_zero_zero (m e h δ s : ℝ) : field m e h δ s ![0, 0] = 0 := by
  funext i; fin_cases i <;> simp [field, uDot, vDot]

private lemma field_zero_ev (m e h δ s : ℝ) (hsd : s + δ ≠ 0) :
    field m e h δ s ![0, s / (s + δ)] = 0 := by
  funext i
  fin_cases i
  · simp [field, uDot]
  · simp [field, vDot]
    field_simp
    ring

private lemma jacobian_zero_zero (m e h δ s : ℝ) :
    jacobian m e h δ s 0 0 = !![-e, 0; 0, s] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacobian]

private lemma jacobian_zero_ev (m e h δ s : ℝ) (hsd : s + δ ≠ 0) :
    jacobian m e h δ s 0 (s / (s + δ)) =
      !![dispersalGain s δ - e, 0; dispersalGain s δ, -s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian, dispersalGain] <;> field_simp <;> ring

private lemma saddle_zero_zero (m : ℝ) (he : 0 < e) (hs : 0 < s) :
    linearType (jacobian m e h δ s 0 0).trace (jacobian m e h δ s 0 0).det = .saddle := by
  rw [jacobian_zero_zero, linearType_eq_saddle_iff, Matrix.det_fin_two_of]
  nlinarith [mul_pos he hs]

private lemma saddle_zero_ev (m : ℝ) (hs : 0 < s) (hδ : 0 < δ) (heB : e < dispersalGain s δ) :
    linearType (jacobian m e h δ s 0 (s / (s + δ))).trace
      (jacobian m e h δ s 0 (s / (s + δ))).det = .saddle := by
  rw [jacobian_zero_ev m e h δ s (by positivity), linearType_eq_saddle_iff,
    Matrix.det_fin_two_of]
  nlinarith [mul_pos hs (sub_pos.2 heB)]

private lemma stable_zero_ev (hm : 0 < m) (hs : 0 < s) (hδ : 0 < δ)
    (hBe : dispersalGain s δ < e) :
    IsLocallyExponentiallyStable (field m e h δ s) ![0, s / (s + δ)] := by
  have hsd : s + δ ≠ 0 := by positivity
  have hJ : (jacobian m e h δ s 0 (s / (s + δ))).IsHurwitz := by
    rw [isHurwitz_iff_trace_neg_and_det_pos, jacobian_zero_ev m e h δ s hsd,
      Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    constructor <;> nlinarith [mul_pos hs (sub_pos.2 hBe)]
  exact MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
    (field_zero_ev m e h δ s hsd)
    (hasFDerivAt_field m e h δ s 0 _ (by rw [add_zero]; exact hm.ne')) hJ

-- The determinant of `J` on the line `v = (s + δ u) / (s + δ)`.
private lemma det_jacobian_line (hs : 0 < s) (hδ : 0 < δ) {u : ℝ} (hmu : m + u ≠ 0) :
    (jacobian m e h δ s u ((s + δ * u) / (s + δ))).det =
      u * (s + δ * u) * (2 * (h + dispersalGain s δ) * u +
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ)) / (m + u) +
        (s + δ * u) * m * ((h + dispersalGain s δ) * u ^ 2 +
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * u +
            m * (e - dispersalGain s δ)) / (m + u) ^ 2 := by
  have hsd : s + δ ≠ 0 := by positivity
  rw [jacobian, Matrix.det_fin_two_of, dispersalGain]
  field_simp
  ring

-- At a positive root `r`, the type of `J` follows the sign of `2 a r + b`.
private lemma linearType_at_root (hm : 0 < m) (hs : 0 < s) (hδ : 0 < δ) {r : ℝ} (hr : 0 < r)
    (hQ : (h + dispersalGain s δ) * r ^ 2 +
      (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * r +
        m * (e - dispersalGain s δ) = 0) :
    (2 * (h + dispersalGain s δ) * r +
        (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) < 0 →
      linearType (jacobian m e h δ s r ((s + δ * r) / (s + δ))).trace
        (jacobian m e h δ s r ((s + δ * r) / (s + δ))).det = .saddle) ∧
    (0 < 2 * (h + dispersalGain s δ) * r +
        (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) →
      linearType (jacobian m e h δ s r ((s + δ * r) / (s + δ))).trace
        (jacobian m e h δ s r ((s + δ * r) / (s + δ))).det = .stableNode) ∧
    (2 * (h + dispersalGain s δ) * r +
        (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) = 0 →
      (jacobian m e h δ s r ((s + δ * r) / (s + δ))).det = 0 ∧
        (jacobian m e h δ s r ((s + δ * r) / (s + δ))).trace < 0) := by
  have hsd : 0 < s + δ := by positivity
  have hmr : 0 < m + r := by positivity
  have hdet := det_jacobian_line (e := e) (h := h) hs hδ hmr.ne'
  rw [hQ, mul_zero, zero_div, add_zero] at hdet
  have h01 : 0 ≤ jacobian m e h δ s r ((s + δ * r) / (s + δ)) 0 1 *
      jacobian m e h δ s r ((s + δ * r) / (s + δ)) 1 0 := by
    change 0 ≤ δ * r * (δ * ((s + δ * r) / (s + δ)))
    positivity
  have h11 : jacobian m e h δ s r ((s + δ * r) / (s + δ)) 1 1 < 0 := by
    change s - 2 * (s + δ) * ((s + δ * r) / (s + δ)) + δ * r < 0
    have h2 : 2 * (s + δ) * ((s + δ * r) / (s + δ)) = 2 * (s + δ * r) := by field_simp
    rw [h2]
    nlinarith [mul_pos hδ hr]
  obtain ⟨hsad, hnode, hdeg⟩ := linearType_of_mul_offDiag_nonneg _ h01 h11
  have hpos : 0 < r * (s + δ * r) := by positivity
  refine ⟨fun hneg => hsad ?_, fun hp => hnode ?_, fun h0 => ?_⟩
  · rw [hdet]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hneg) hmr
  · rw [hdet]; positivity
  · have hz : (jacobian m e h δ s r ((s + δ * r) / (s + δ))).det = 0 := by
      rw [hdet, h0, mul_zero, zero_div]
    exact ⟨hz, (hdeg hz).2⟩

-- `J (s + δ, δ)` on the line `v = (s + δ u) / (s + δ)`.
private lemma jacobian_line_mulVec (hs : 0 < s) (hδ : 0 < δ) {u : ℝ} (hmu : m + u ≠ 0) :
    jacobian m e h δ s u ((s + δ * u) / (s + δ)) *ᵥ ![s + δ, δ] =
      ![(s + δ) * (-(u * (2 * (h + dispersalGain s δ) * u +
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ))) / (m + u) -
        m * ((h + dispersalGain s δ) * u ^ 2 +
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * u +
            m * (e - dispersalGain s δ)) / (m + u) ^ 2), 0] := by
  have hsd : s + δ ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobian, dispersalGain] <;>
    field_simp <;> ring

-- `(s + δ u, δ u) J` on the line `v = (s + δ u) / (s + δ)`.
private lemma jacobian_line_vecMul (hs : 0 < s) (hδ : 0 < δ) {u : ℝ} (hmu : m + u ≠ 0) :
    ![s + δ * u, δ * u] ᵥ* jacobian m e h δ s u ((s + δ * u) / (s + δ)) =
      ![(s + δ * u) * (-(u * (2 * (h + dispersalGain s δ) * u +
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ))) / (m + u) -
        m * ((h + dispersalGain s δ) * u ^ 2 +
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * u +
            m * (e - dispersalGain s δ)) / (m + u) ^ 2), 0] := by
  have hsd : s + δ ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, jacobian, dispersalGain] <;>
    field_simp <;> ring

-- The derivative in `m` of `(w₀, w₁) · F(u, v; m)`.
private lemma hasDerivAt_dot_field (e h δ s u v w₀ w₁ : ℝ) {m : ℝ} (hmu : m + u ≠ 0) :
    HasDerivAt (fun m' => ![w₀, w₁] ⬝ᵥ field m' e h δ s ![u, v])
      (w₀ * -(u ^ 2 / (m + u) ^ 2)) m := by
  have h1 : HasDerivAt (fun m' : ℝ => m' + u) 1 m := (hasDerivAt_id m).add_const u
  have h2 := (hasDerivAt_const m u).div h1 hmu
  have h3 := ((((h2.sub_const e).sub_const (h * u)).const_mul u).add_const
    (δ * u * (v - u))).const_mul w₀ |>.add_const (w₁ * vDot s δ u v)
  have hfun : (fun m' => ![w₀, w₁] ⬝ᵥ field m' e h δ s ![u, v]) = fun m' =>
      w₀ * (u * (u / (m' + u) - e - h * u) + δ * u * (v - u)) + w₁ * vDot s δ u v := by
    funext m'
    simp [dotProduct, Fin.sum_univ_two, field, uDot]
  rw [hfun]
  convert h3 using 1
  field_simp
  ring

-- The derivative at `t = 0` of the first row of `J(u + t (s + δ), v + t δ) (s + δ, δ)`.
private lemma hasDerivAt_row0 (m e h δ s u v : ℝ) (hmu : m + u ≠ 0) :
    HasDerivAt (fun t : ℝ => ((2 * m + (u + t * (s + δ))) * (u + t * (s + δ)) /
        (m + (u + t * (s + δ))) ^ 2 - 2 * (h + δ) * (u + t * (s + δ)) - e +
          δ * (v + t * δ)) * (s + δ) + δ * (u + t * (s + δ)) * δ)
      ((s + δ) * ((s + δ) * (2 * m ^ 2 / (m + u) ^ 3) - 2 * (h + δ) * (s + δ) + δ * δ) +
        δ * (s + δ) * δ) 0 := by
  have hU : HasDerivAt (fun t : ℝ => u + t * (s + δ)) (s + δ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (s + δ)).const_add u
  have hV : HasDerivAt (fun t : ℝ => v + t * δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δ).const_add v
  have hN := (hU.const_add (2 * m)).mul hU
  have hD := (hU.const_add m).pow 2
  have hne : (m + (u + 0 * (s + δ))) ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hmu
  have hQ := hN.div hD hne
  have h00 := ((hQ.sub (hU.const_mul (2 * (h + δ)))).sub_const e).add (hV.const_mul δ)
  have hrow := (h00.mul_const (s + δ)).add ((hU.const_mul δ).mul_const δ)
  convert hrow using 1
  simp only [Pi.pow_apply, Pi.mul_apply, zero_mul, add_zero, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

-- The derivative at `t = 0` of `(w₀, w₁) · J(u + t (s + δ), v + t δ) (s + δ, δ)`.
private lemma hasDerivAt_dot_jacobian (m e h δ s u v w₀ w₁ : ℝ) (hmu : m + u ≠ 0) :
    HasDerivAt (fun t : ℝ => ![w₀, w₁] ⬝ᵥ
        (jacobian m e h δ s (u + t * (s + δ)) (v + t * δ) *ᵥ ![s + δ, δ]))
      (w₀ * ((s + δ) * ((s + δ) * (2 * m ^ 2 / (m + u) ^ 3) - 2 * (h + δ) * (s + δ) +
        δ * δ) + δ * (s + δ) * δ)) 0 := by
  have hfun : (fun t : ℝ => ![w₀, w₁] ⬝ᵥ
      (jacobian m e h δ s (u + t * (s + δ)) (v + t * δ) *ᵥ ![s + δ, δ])) = fun t =>
        w₀ * (((2 * m + (u + t * (s + δ))) * (u + t * (s + δ)) /
          (m + (u + t * (s + δ))) ^ 2 - 2 * (h + δ) * (u + t * (s + δ)) - e +
            δ * (v + t * δ)) * (s + δ) + δ * (u + t * (s + δ)) * δ) +
        w₁ * (δ * v * (s + δ) + (s - 2 * (s + δ) * v + δ * u) * δ) := by
    funext t
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacobian, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring
  rw [hfun]
  exact ((hasDerivAt_row0 m e h δ s u v hmu).const_mul w₀).add_const _

end Linearization

/-! ### Main theorem -/

section Main

private lemma continuous_onLine (s δ : ℝ) : Continuous (onLine s δ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun u : ℝ => u
    fun_prop
  · change Continuous fun u : ℝ => (s + δ * u) / (s + δ)
    fun_prop

/-- **Equilibria of the two-patch Allee model with nonlinear dispersal.** Let `0 < e < 1` and
`h, δ, s > 0`, and write `B = dispersalGain s δ`, `F = field m e h δ s`, `J = jacobian m e h δ s`
and `Q_m(u) = (h + B) u² + (m (h + B) + e - 1 - B) u + m (e - B)`. Then:

1. for every `m`, `F (0, 0) = 0` and `F (0, s / (s + δ)) = 0`;
2. for `m > 0`, `z ∈ positiveEquilibria m e h δ s` iff `0 < z 0`, `z 1 = (s + δ z 0) / (s + δ)`
   and `Q_m(z 0) = 0`;
3. if `e < B`, then for every `m > 0` the set of positive equilibria has exactly one element;
4. if `e = B` and `m > 0`, it has exactly one element when `m < 1 / (h + B)` and is empty when
   `m ≥ 1 / (h + B)`;
5. if `B < e`, then `m⋆ = (1 - √(e - B))² / (h + B)` is positive and there is `u₃ > 0` with
   `Q_{m⋆}(u) = (h + B) (u - u₃)²` for all `u`; writing `E₃ = (u₃, (s + δ u₃) / (s + δ))` and
   `w = (s + δ u₃, δ u₃)`:
   * there are `z₁, z₂ : ℝ → (Fin 2 → ℝ)` such that for `0 < m < m⋆` the positive equilibria are
     exactly `z₁ m ≠ z₂ m`, the trace–determinant type (`linearType`) of `J` is `saddle` at `z₁ m`
     and `stableNode` at `z₂ m`, and `z₁ m → E₃` and `z₂ m → E₃` as `m → m⋆` with `m < m⋆`;
   * the positive equilibria for `m = m⋆` are exactly `E₃`, where `det J = 0`, `tr J < 0`,
     `J (s + δ, δ) = 0` and `w J = 0`;
   * `m ↦ w · field m e h δ s E₃` has a nonzero derivative at `m⋆`, and
     `t ↦ w · jacobian m⋆ e h δ s (u₃ + t (s + δ)) ((s + δ u₃) / (s + δ) + t δ) (s + δ, δ)` has
     a nonzero derivative at `0`;
   * for `m > m⋆` there is no positive equilibrium;
6. for every `m`, the type of `J(0, 0)` is `saddle`;
7. if `B < e` and `m > 0`, then `(0, s / (s + δ))` is locally exponentially stable for
   `z' = F(z)`;
8. if `e < B`, then for every `m` the type of `J(0, s / (s + δ))` is `saddle`;
9. for `m > 0` and `u ≥ 0`, `F` has Fréchet derivative `J(u, v)` at `(u, v)`.

Source: Y. Xia, L. Chen, V. Srivastava and R. D. Parshad, Mathematical Biosciences and
Engineering 20 (2023), 19781–19807 (numbering as in arXiv:2310.10558v1, the version read):
part 1, Section 2.1, part (i); part 2, Section 2.1, part (iii), with equation (2.2); parts 3 and
4 and the counts in part 5, Theorem 2.2, with `m⋆` and the root `u₃` given there; the matrix `J`
of part 9, (2.4); parts 6 and 8, Theorem 2.3 (1) and (2); the saddle type at `z₁ m`,
Theorem 2.5 (2); at `E₃`, `det J = 0` and `tr J < 0`, the null vectors (multiples of the
source's eigenvectors `(1, δ / (s + δ))` and `(1, δ u₃ / (s + δ u₃))`), the derivative in `m` and
the two nonzero quantities, the proof of Theorem 2.8. Derived here: the stable-node type at
`z₂ m`, where Theorem 2.5 (1) states stability; the convergence of `z₁ m` and `z₂ m` to `E₃`;
the identity `Q_{m⋆}(u) = (h + B) (u - u₃)²`; the second quantity's form as a derivative along a
line; and the local exponential stability of part 7, where Theorem 2.3 (2) states local
stability. -/
theorem equilibria_saddleNode {e h δ s : ℝ} (he : 0 < e) (he1 : e < 1) (hh : 0 < h)
    (hδ : 0 < δ) (hs : 0 < s) :
    (∀ m, field m e h δ s ![0, 0] = 0 ∧ field m e h δ s ![0, s / (s + δ)] = 0) ∧
    (∀ m, 0 < m → ∀ z, z ∈ positiveEquilibria m e h δ s ↔
      0 < z 0 ∧ z 1 = (s + δ * z 0) / (s + δ) ∧
        (h + dispersalGain s δ) * z 0 ^ 2 +
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * z 0 +
            m * (e - dispersalGain s δ) = 0) ∧
    (e < dispersalGain s δ → ∀ m, 0 < m → (positiveEquilibria m e h δ s).encard = 1) ∧
    (e = dispersalGain s δ → ∀ m, 0 < m →
      (m < 1 / (h + dispersalGain s δ) → (positiveEquilibria m e h δ s).encard = 1) ∧
      (1 / (h + dispersalGain s δ) ≤ m → positiveEquilibria m e h δ s = ∅)) ∧
    (dispersalGain s δ < e → ∃ mstar u₃ : ℝ, 0 < mstar ∧
      mstar = (1 - √(e - dispersalGain s δ)) ^ 2 / (h + dispersalGain s δ) ∧ 0 < u₃ ∧
      (∀ u, (h + dispersalGain s δ) * u ^ 2 +
          (mstar * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * u +
            mstar * (e - dispersalGain s δ) = (h + dispersalGain s δ) * (u - u₃) ^ 2) ∧
      (∃ z₁ z₂ : ℝ → Fin 2 → ℝ,
        (∀ m, 0 < m → m < mstar →
          positiveEquilibria m e h δ s = {z₁ m, z₂ m} ∧ z₁ m ≠ z₂ m ∧
          linearType (jacobian m e h δ s (z₁ m 0) (z₁ m 1)).trace
            (jacobian m e h δ s (z₁ m 0) (z₁ m 1)).det = .saddle ∧
          linearType (jacobian m e h δ s (z₂ m 0) (z₂ m 1)).trace
            (jacobian m e h δ s (z₂ m 0) (z₂ m 1)).det = .stableNode) ∧
        Tendsto z₁ (𝓝[<] mstar) (𝓝 ![u₃, (s + δ * u₃) / (s + δ)]) ∧
        Tendsto z₂ (𝓝[<] mstar) (𝓝 ![u₃, (s + δ * u₃) / (s + δ)])) ∧
      positiveEquilibria mstar e h δ s = {![u₃, (s + δ * u₃) / (s + δ)]} ∧
      (jacobian mstar e h δ s u₃ ((s + δ * u₃) / (s + δ))).det = 0 ∧
      (jacobian mstar e h δ s u₃ ((s + δ * u₃) / (s + δ))).trace < 0 ∧
      jacobian mstar e h δ s u₃ ((s + δ * u₃) / (s + δ)) *ᵥ ![s + δ, δ] = 0 ∧
      ![s + δ * u₃, δ * u₃] ᵥ* jacobian mstar e h δ s u₃ ((s + δ * u₃) / (s + δ)) = 0 ∧
      (∃ d : ℝ, HasDerivAt (fun m => ![s + δ * u₃, δ * u₃] ⬝ᵥ
          field m e h δ s ![u₃, (s + δ * u₃) / (s + δ)]) d mstar ∧ d ≠ 0) ∧
      (∃ d : ℝ, HasDerivAt (fun t => ![s + δ * u₃, δ * u₃] ⬝ᵥ
          (jacobian mstar e h δ s (u₃ + t * (s + δ)) ((s + δ * u₃) / (s + δ) + t * δ) *ᵥ
            ![s + δ, δ])) d 0 ∧ d ≠ 0) ∧
      (∀ m, mstar < m → positiveEquilibria m e h δ s = ∅)) ∧
    (∀ m, linearType (jacobian m e h δ s 0 0).trace (jacobian m e h δ s 0 0).det = .saddle) ∧
    (∀ m, 0 < m → dispersalGain s δ < e →
      IsLocallyExponentiallyStable (field m e h δ s) ![0, s / (s + δ)]) ∧
    (∀ m, e < dispersalGain s δ →
      linearType (jacobian m e h δ s 0 (s / (s + δ))).trace
        (jacobian m e h δ s 0 (s / (s + δ))).det = .saddle) ∧
    (∀ m u v, 0 < m → 0 ≤ u → HasFDerivAt (field m e h δ s)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian m e h δ s u v))) ![u, v]) := by
  have hB := dispersalGain_pos hs hδ
  have hsd : s + δ ≠ 0 := by positivity
  have ha : 0 < h + dispersalGain s δ := by linarith
  refine ⟨fun m => ⟨field_zero_zero m e h δ s, field_zero_ev m e h δ s hsd⟩,
    fun m hm z => mem_positiveEquilibria_iff hm hs hδ z, ?_, ?_, ?_,
    fun m => saddle_zero_zero m he hs, fun m hm hBe => stable_zero_ev hm hs hδ hBe,
    fun m heB => saddle_zero_ev m hs hδ heB,
    fun m u v hm hu => hasFDerivAt_field m e h δ s u v (by positivity)⟩
  · -- `e < B`: one positive equilibrium.
    intro heB m hm
    rw [encard_positiveEquilibria hm hs hδ,
      posRoots_of_neg ha (mul_neg_of_pos_of_neg hm (by linarith)), encard_singleton]
  · -- `e = B`.
    intro heB m hm
    have hc : m * (e - dispersalGain s δ) = 0 := by rw [heB, sub_self, mul_zero]
    have hb : m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ =
        m * (h + dispersalGain s δ) - 1 := by rw [heB]; ring
    refine ⟨fun hlt => ?_, fun hle => ?_⟩
    · have hb' : m * (h + dispersalGain s δ) - 1 < 0 := by
        rw [lt_div_iff₀ ha] at hlt; linarith
      rw [encard_positiveEquilibria hm hs hδ, hc, hb, posRoots_zero_of_neg ha hb',
        encard_singleton]
    · have hb' : 0 ≤ m * (h + dispersalGain s δ) - 1 := by
        rw [div_le_iff₀ ha] at hle; linarith
      rw [positiveEquilibria_eq_image hm hs hδ, hc, hb, posRoots_zero_of_nonneg ha hb',
        image_empty]
  · -- `B < e < 1`.
    intro hBe
    have hEB : 0 < e - dispersalGain s δ := sub_pos.2 hBe
    obtain ⟨t, ht⟩ : ∃ t, √(e - dispersalGain s δ) = t := ⟨_, rfl⟩
    have ht2 : t ^ 2 = e - dispersalGain s δ := by rw [← ht, Real.sq_sqrt hEB.le]
    have ht0 : 0 < t := by rw [← ht]; exact Real.sqrt_pos.2 hEB
    have ht1 : t < 1 := by rw [← ht, Real.sqrt_lt' one_pos]; linarith
    rw [ht]
    have hmstar : 0 < (1 - t) ^ 2 / (h + dispersalGain s δ) :=
      div_pos (pow_pos (sub_pos.2 ht1) 2) ha
    have hu₃ : 0 < t * (1 - t) / (h + dispersalGain s δ) :=
      div_pos (mul_pos ht0 (sub_pos.2 ht1)) ha
    -- The quadratic at `m⋆` is `a (u - u₃)²`.
    have hsq : ∀ u, (h + dispersalGain s δ) * u ^ 2 +
        ((1 - t) ^ 2 / (h + dispersalGain s δ) * (h + dispersalGain s δ) + e - 1 -
          dispersalGain s δ) * u +
        (1 - t) ^ 2 / (h + dispersalGain s δ) * (e - dispersalGain s δ) =
          (h + dispersalGain s δ) * (u - t * (1 - t) / (h + dispersalGain s δ)) ^ 2 := by
      intro u
      rw [coef_at ha ht2, ← ht2]
      field_simp
      ring
    -- The two branches below `m⋆`.
    set r₁ : ℝ → ℝ := fun m =>
      (-(m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) -
        √((m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) ^ 2 -
          4 * (h + dispersalGain s δ) * (m * (e - dispersalGain s δ)))) /
        (2 * (h + dispersalGain s δ)) with hr₁
    set r₂ : ℝ → ℝ := fun m =>
      (-(m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) +
        √((m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) ^ 2 -
          4 * (h + dispersalGain s δ) * (m * (e - dispersalGain s δ)))) /
        (2 * (h + dispersalGain s δ)) with hr₂
    have hr₁c : Continuous r₁ := by rw [hr₁]; fun_prop
    have hr₂c : Continuous r₂ := by rw [hr₂]; fun_prop
    have hr₁m : r₁ ((1 - t) ^ 2 / (h + dispersalGain s δ)) =
        t * (1 - t) / (h + dispersalGain s δ) := by
      simp only [hr₁]
      rw [disc_at ha ht2, Real.sqrt_zero, sub_zero, coef_at ha ht2]
      field_simp
    have hr₂m : r₂ ((1 - t) ^ 2 / (h + dispersalGain s δ)) =
        t * (1 - t) / (h + dispersalGain s δ) := by
      simp only [hr₂]
      rw [disc_at ha ht2, Real.sqrt_zero, add_zero, coef_at ha ht2]
      field_simp
    -- Facts at `E₃`.
    set u₃ := t * (1 - t) / (h + dispersalGain s δ) with hu₃def
    set mstar := (1 - t) ^ 2 / (h + dispersalGain s δ) with hmstardef
    have hmu₃ : 0 < mstar + u₃ := by positivity
    have hQ₃ : (h + dispersalGain s δ) * u₃ ^ 2 +
        (mstar * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * u₃ +
          mstar * (e - dispersalGain s δ) = 0 := by
      rw [hsq u₃, sub_self]; ring
    have hlin₃ : 2 * (h + dispersalGain s δ) * u₃ +
        (mstar * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) = 0 := by
      rw [coef_at ha ht2, hu₃def]
      field_simp
      ring
    obtain ⟨-, -, hdeg₃⟩ := linearType_at_root hmstar hs hδ hu₃ hQ₃
    obtain ⟨hdet₃, htr₃⟩ := hdeg₃ hlin₃
    -- `m / (m + u₃)² = a` at `E₃`.
    have hK : mstar / (mstar + u₃) ^ 2 = h + dispersalGain s δ := by
      have key : mstar / (mstar + u₃) ^ 2 - (h + dispersalGain s δ) +
          (2 * (h + dispersalGain s δ) * u₃ +
            (mstar * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ)) / (mstar + u₃) =
          ((h + dispersalGain s δ) * u₃ ^ 2 +
            (mstar * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) * u₃ +
              mstar * (e - dispersalGain s δ)) / (mstar + u₃) ^ 2 := by
        field_simp
        ring
      rw [hlin₃, hQ₃, zero_div, zero_div, add_zero, sub_eq_zero] at key
      exact key
    refine ⟨mstar, u₃, hmstar, rfl, hu₃, hsq, ⟨fun m => onLine s δ (r₁ m),
      fun m => onLine s δ (r₂ m), fun m hm hlt => ?_, ?_, ?_⟩, ?_, hdet₃, htr₃, ?_, ?_, ?_, ?_,
      fun m hlt => ?_⟩
    · -- Two positive equilibria, a saddle and a stable node.
      have hma : m * (h + dispersalGain s δ) < (1 - t) ^ 2 := (lt_div_iff₀ ha).1 hlt
      have hroots := posRoots_below ha ht2 ht0 ht1 hm hma
      have hD : 0 < (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) ^ 2 -
          4 * (h + dispersalGain s δ) * (m * (e - dispersalGain s δ)) := by
        rw [disc_factor ht2]
        exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
      have hsqrt := Real.sqrt_pos.2 hD
      have hmem₁ : r₁ m ∈ posRoots (h + dispersalGain s δ)
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ)
          (m * (e - dispersalGain s δ)) := by
        rw [hroots]; exact Or.inl rfl
      have hmem₂ : r₂ m ∈ posRoots (h + dispersalGain s δ)
          (m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ)
          (m * (e - dispersalGain s δ)) := by
        rw [hroots]; exact Or.inr rfl
      have e₁ : 2 * (h + dispersalGain s δ) * r₁ m =
          -(m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) -
            √((m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) ^ 2 -
              4 * (h + dispersalGain s δ) * (m * (e - dispersalGain s δ))) := by
        simp only [hr₁]; field_simp
      have e₂ : 2 * (h + dispersalGain s δ) * r₂ m =
          -(m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) +
            √((m * (h + dispersalGain s δ) + e - 1 - dispersalGain s δ) ^ 2 -
              4 * (h + dispersalGain s δ) * (m * (e - dispersalGain s δ))) := by
        simp only [hr₂]; field_simp
      have hne : r₁ m ≠ r₂ m := by
        intro heq
        have h2 : 2 * (h + dispersalGain s δ) * r₁ m = 2 * (h + dispersalGain s δ) * r₂ m := by
          rw [heq]
        rw [e₁, e₂] at h2
        linarith
      refine ⟨by rw [positiveEquilibria_eq_image hm hs hδ, hroots, image_pair],
        (onLine_injective s δ).ne hne, ?_, ?_⟩
      · obtain ⟨hsad, -, -⟩ := linearType_at_root hm hs hδ hmem₁.1 hmem₁.2
        refine hsad ?_
        rw [e₁]
        linarith
      · obtain ⟨-, hnode, -⟩ := linearType_at_root hm hs hδ hmem₂.1 hmem₂.2
        refine hnode ?_
        rw [e₂]
        linarith
    · have hc := ((continuous_onLine s δ).comp hr₁c).tendsto mstar
      simp only [Function.comp_def, hr₁m] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · have hc := ((continuous_onLine s δ).comp hr₂c).tendsto mstar
      simp only [Function.comp_def, hr₂m] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · -- One positive equilibrium at `m⋆`.
      rw [positiveEquilibria_eq_image hmstar hs hδ, posRoots_at ha ht2 ht0 ht1, image_singleton]
      rfl
    · rw [jacobian_line_mulVec hs hδ hmu₃.ne', hlin₃, hQ₃]
      ext i; fin_cases i <;> simp
    · rw [jacobian_line_vecMul hs hδ hmu₃.ne', hlin₃, hQ₃]
      ext i; fin_cases i <;> simp
    · refine ⟨_, hasDerivAt_dot_field e h δ s u₃ _ _ _ hmu₃.ne', ?_⟩
      have : 0 < (s + δ * u₃) * (u₃ ^ 2 / (mstar + u₃) ^ 2) := by positivity
      intro h0
      have : (s + δ * u₃) * -(u₃ ^ 2 / (mstar + u₃) ^ 2) = -((s + δ * u₃) *
        (u₃ ^ 2 / (mstar + u₃) ^ 2)) := by ring
      linarith
    · refine ⟨_, hasDerivAt_dot_jacobian mstar e h δ s u₃ _ _ _ hmu₃.ne', ?_⟩
      have key : (s + δ) * ((s + δ) * (2 * mstar ^ 2 / (mstar + u₃) ^ 3) -
          2 * (h + δ) * (s + δ) + δ * δ) + δ * (s + δ) * δ +
            2 * (s + δ) ^ 2 * (h + dispersalGain s δ) * u₃ / (mstar + u₃) =
          2 * (s + δ) ^ 2 * (mstar / (mstar + u₃)) *
            (mstar / (mstar + u₃) ^ 2 - (h + dispersalGain s δ)) := by
        rw [dispersalGain]
        field_simp
        ring
      rw [hK, sub_self, mul_zero] at key
      have hneg : (s + δ) * ((s + δ) * (2 * mstar ^ 2 / (mstar + u₃) ^ 3) -
          2 * (h + δ) * (s + δ) + δ * δ) + δ * (s + δ) * δ < 0 := by
        have : 0 < 2 * (s + δ) ^ 2 * (h + dispersalGain s δ) * u₃ / (mstar + u₃) := by
          positivity
        linarith
      have hw : 0 < s + δ * u₃ := by positivity
      exact (mul_neg_of_pos_of_neg hw hneg).ne
    · -- No positive equilibrium above `m⋆`.
      have hm : 0 < m := lt_trans hmstar hlt
      have hma : (1 - t) ^ 2 < m * (h + dispersalGain s δ) := (div_lt_iff₀ ha).1 hlt
      rw [positiveEquilibria_eq_image hm hs hδ, posRoots_above ha ht2 ht0 hm hma, image_empty]

end Main

end Domains.Biology.Ecology.TwoPatchAlleeNonlinearDispersal
