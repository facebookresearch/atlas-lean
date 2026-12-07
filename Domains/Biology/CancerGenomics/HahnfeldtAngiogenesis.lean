/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Hahnfeldt–Panigrahy–Folkman–Hlatky field on the angiogenic square

A tumour of size `x` with angiogenic capacity `θ` (the carrying capacity set by its vasculature)
grows by the Hahnfeldt–Panigrahy–Folkman–Hlatky dynamics `X' = G(X)`,

  `G(x, θ) = (a x log (θ / x), c x - d θ x ^ (2 / 3))`,

with `a, c, d > 0`. Benzekry studies it on the square `Ω = (1, b) × (1, b)`, where
`b = (c / d) ^ (3 / 2)`, as the velocity field of a metastasis density.

## Main definitions

* `Params`: the rates `a, c, d` with `0 < a`, `0 < d < c`.
* `Params.b`, `Params.G`, `Params.divG`: the side `b`, the field `G` and its divergence.
* `Params.square`, `Params.closedSquare`, `Params.boundary`: `Ω`, its closure and `Γ = ∂Ω`.
* `Params.edge₁` … `Params.edge₄`, `Params.outwardNormal`, `Params.inflowSpeed`: the open sides
  of `Γ`, the outward unit normal `ν` and the inflow speed `-G · ν`.
* `Params.flow`: the forward flow `Φ_τ(σ)` of `G` from a point of the closed square.
* `Params.jacobianAbs`: the Jacobian factor `-G · ν(σ) exp (∫₀^τ div G(Φ_s(σ)) ds)`.

## Main results

* `Params.G_corner`, `Params.G_eq_zero_iff`: `(b, b)` is the only zero of `G` with positive
  coordinates.
* `Params.inflowSpeed_pos`: `-G · ν > 0` on `Γ` away from its four corners, with the exact
  value on each side (`Params.inflowSpeed_of_mem_edge₁` …).
* `Params.hasFDerivAt_G`, `Params.divergence_G`: the Jacobian matrix of `G` and
  `div G = a (log (θ / x) - 1) - d x ^ (2 / 3)`.
* `Params.hasFDerivAt_G_corner`, `Params.cornerLinearization_eigenvalue_iff`: the linearization
  at `(b, b)` and its two negative eigenvalues (a stable node).
* `Params.flow_mem_closedSquare`, `Params.hasDerivWithinAt_flow`, `Params.eqOn_flow`: the closed
  square is forward invariant, and the flow is its unique solution.

## Conventions

* We assume `d < c`, equivalently `b > 1`, so that `Ω` is a nonempty square.
* `G` and `div G` are total functions built from `Real.log` and `Real.rpow`; they have their
  meaning on the positive quadrant, which contains the closed square.
* The outward normal is defined off the four corners of `Γ`; at a corner its value is a fixed
  convention (`(-1, 0)` on `x = 1`, `(1, 0)` on `x = b`).
* `Params.flow τ σ` is the flow for `σ` in the closed square and `τ ≥ 0`; for `τ ≤ 0` it is `σ`,
  and for `σ` outside the closed square it is the flow of a Lipschitz extension of `G`.

## References

* S. Benzekry, "Mathematical analysis of a two-dimensional population model of metastatic growth
  including angiogenesis", arXiv:1009.2863 (2010), Section 2.1 (equations (2)–(5), Proposition
  2.1), <https://doi.org/10.48550/arXiv.1009.2863>.
* P. Hahnfeldt, D. Panigrahy, J. Folkman, L. Hlatky, "Tumor development under angiogenic
  signaling: a dynamical theory of tumor growth, treatment response, and postvascular dormancy",
  Cancer Research 59 (1999), 4770–4775.
-/

open Real Set Filter Topology

@[expose] public section

namespace Domains.Biology.CancerGenomics.HahnfeldtAngiogenesis

/-- **Parameters of the Hahnfeldt–Panigrahy–Folkman–Hlatky growth field.** The Gompertz rate
`a > 0` of tumour size and the stimulation and inhibition rates `c` and `d` of the angiogenic
capacity, with `0 < d < c`, so that the side `b = (c / d) ^ (3 / 2)` of the square exceeds `1`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, equations (2) and (3). -/
structure Params where
  /-- The Gompertz growth rate of the tumour size. -/
  a : ℝ
  /-- The stimulation rate of the angiogenic capacity. -/
  c : ℝ
  /-- The inhibition rate of the angiogenic capacity. -/
  d : ℝ
  a_pos : 0 < a
  d_pos : 0 < d
  d_lt_c : d < c

namespace Params

variable (p : Params)

theorem c_pos : 0 < p.c := p.d_pos.trans p.d_lt_c

/-- **Side of the angiogenic square.** `b = (c / d) ^ (3 / 2)`, the common size and angiogenic
capacity of the stationary tumour.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `b`, `Ω` and `Γ`. -/
noncomputable def b : ℝ := (p.c / p.d) ^ ((3 : ℝ) / 2)

/-- **The Hahnfeldt–Panigrahy–Folkman–Hlatky field.** For size `x` and angiogenic capacity `θ`,
`G(x, θ) = (a x log (θ / x), c x - d θ x ^ (2 / 3))`, with `Real.log` and `Real.rpow`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, equations (2)–(4). -/
noncomputable def G (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.a * z.1 * Real.log (z.2 / z.1), p.c * z.1 - p.d * z.2 * z.1 ^ ((2 : ℝ) / 3))

/-- **Divergence of the growth field.** `div G(x, θ) = a (log (θ / x) - 1) - d x ^ (2 / 3)`;
`Params.divergence_G` shows it is the trace of the derivative of `G` on the positive quadrant.

Source: S. Benzekry, arXiv:1009.2863 (2010), Proposition 2.1, equation (5). -/
noncomputable def divG (z : ℝ × ℝ) : ℝ :=
  p.a * (Real.log (z.2 / z.1) - 1) - p.d * z.1 ^ ((2 : ℝ) / 3)

/-- **The angiogenic square.** `Ω = (1, b) × (1, b)`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Ω`. -/
noncomputable def square : Set (ℝ × ℝ) := Ioo 1 p.b ×ˢ Ioo 1 p.b

/-- **The closed angiogenic square.** `[1, b] × [1, b]`, the closure of `Ω`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Ω`. -/
noncomputable def closedSquare : Set (ℝ × ℝ) := Icc 1 p.b ×ˢ Icc 1 p.b

/-- **Boundary of the angiogenic square.** `Γ = [1, b]² \ (1, b)²`, the frontier of `Ω`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Γ`. -/
noncomputable def boundary : Set (ℝ × ℝ) := p.closedSquare \ p.square

/-- **Left side of the angiogenic square.** `Γ₁ = {1} × (1, b)`, the open side `x = 1`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Γ₁`. -/
noncomputable def edge₁ : Set (ℝ × ℝ) := ({1} : Set ℝ) ×ˢ Ioo 1 p.b

/-- **Top side of the angiogenic square.** `Γ₂ = (1, b) × {b}`, the open side `θ = b`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Γ₂`. -/
noncomputable def edge₂ : Set (ℝ × ℝ) := Ioo 1 p.b ×ˢ ({p.b} : Set ℝ)

/-- **Right side of the angiogenic square.** `Γ₃ = {b} × (1, b)`, the open side `x = b`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Γ₃`. -/
noncomputable def edge₃ : Set (ℝ × ℝ) := ({p.b} : Set ℝ) ×ˢ Ioo 1 p.b

/-- **Bottom side of the angiogenic square.** `Γ₄ = (1, b) × {1}`, the open side `θ = 1`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Γ₄`. -/
noncomputable def edge₄ : Set (ℝ × ℝ) := Ioo 1 p.b ×ˢ ({1} : Set ℝ)

/-- **Outward unit normal of the angiogenic square.** `ν = (-1, 0)` on `x = 1`, `(1, 0)` on
`x = b`, `(0, -1)` on `θ = 1` and `(0, 1)` elsewhere (on `θ = b`). At the four corners, where `Γ`
has no normal, the value is this convention.

Source: S. Benzekry, arXiv:1009.2863 (2010), equations (1) and (8). -/
noncomputable def outwardNormal (σ : ℝ × ℝ) : ℝ × ℝ :=
  if σ.1 = 1 then (-1, 0) else if σ.1 = p.b then (1, 0) else if σ.2 = 1 then (0, -1) else (0, 1)

/-- **Inflow speed of the growth field.** `-G(σ) · ν(σ)`, the speed at which tumours enter the
square through the boundary point `σ`.

Source: S. Benzekry, arXiv:1009.2863 (2010), equation (8). -/
noncomputable def inflowSpeed (σ : ℝ × ℝ) : ℝ :=
  -((p.G σ).1 * (p.outwardNormal σ).1 + (p.G σ).2 * (p.outwardNormal σ).2)

/-! ### The side `b` and the stationary corner -/

private theorem one_lt_ratio : 1 < p.c / p.d := (one_lt_div p.d_pos).2 p.d_lt_c

/-- **The angiogenic square is nondegenerate.** `1 < b = (c / d) ^ (3 / 2)`. -/
theorem one_lt_b : 1 < p.b := Real.one_lt_rpow p.one_lt_ratio (by norm_num)

theorem b_pos : 0 < p.b := one_pos.trans p.one_lt_b

/-- **The side `b` solves `b ^ (2 / 3) = c / d`.** -/
theorem b_rpow_two_thirds : p.b ^ ((2 : ℝ) / 3) = p.c / p.d := by
  unfold b
  rw [← Real.rpow_mul (div_pos p.c_pos p.d_pos).le]
  norm_num

private theorem d_mul_b : p.d * p.b = p.c * p.b ^ ((1 : ℝ) / 3) := by
  have hb : p.b = p.b ^ ((1 : ℝ) / 3) * p.b ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add p.b_pos]; norm_num
  conv_lhs => rw [hb]
  rw [p.b_rpow_two_thirds]
  field_simp [p.d_pos.ne']

/-- **The corner `(b, b)` is stationary.** `G(b, b) = (0, 0)`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1 and Figure 1 (the point `X* = (b, b)`). -/
theorem G_corner : p.G (p.b, p.b) = (0, 0) := by
  have hb := p.b_pos.ne'
  simp only [G, div_self hb, Real.log_one, mul_zero, Prod.mk.injEq, true_and]
  rw [p.b_rpow_two_thirds]
  field_simp [p.d_pos.ne']
  ring

/-- **The stationary tumour of the Hahnfeldt field.** On the open positive quadrant,
`G(x, θ) = (0, 0)` exactly at `(x, θ) = (b, b)` with `b = (c / d) ^ (3 / 2)`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1 and Figure 1 (the point `X* = (b, b)`). -/
theorem G_eq_zero_iff {z : ℝ × ℝ} (hx : 0 < z.1) (hθ : 0 < z.2) :
    p.G z = (0, 0) ↔ z = (p.b, p.b) := by
  constructor
  · intro h
    have h1 : p.a * z.1 * Real.log (z.2 / z.1) = 0 := congrArg Prod.fst h
    have h2 : p.c * z.1 - p.d * z.2 * z.1 ^ ((2 : ℝ) / 3) = 0 := congrArg Prod.snd h
    have hlog : Real.log (z.2 / z.1) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (mul_pos p.a_pos hx).ne'
      · exact h
    have hdiv : z.2 / z.1 = 1 := Real.eq_one_of_pos_of_log_eq_zero (div_pos hθ hx) hlog
    have heq : z.2 = z.1 := (div_eq_one_iff_eq hx.ne').1 hdiv
    rw [heq] at h2
    have key : z.1 * (p.c - p.d * z.1 ^ ((2 : ℝ) / 3)) = 0 := by linear_combination h2
    have hpow : z.1 ^ ((2 : ℝ) / 3) = p.c / p.d := by
      rcases mul_eq_zero.1 key with h | h
      · exact absurd h hx.ne'
      · rw [eq_div_iff p.d_pos.ne']; linarith
    have hxb : z.1 = p.b := by
      have h' : z.1 = (z.1 ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_mul hx.le]; norm_num
      rw [h', hpow]; rfl
    ext
    · exact hxb
    · exact heq.trans hxb
  · rintro rfl
    exact p.G_corner

/-! ### The square and its boundary -/

theorem isOpen_square : IsOpen p.square := isOpen_Ioo.prod isOpen_Ioo

theorem isCompact_closedSquare : IsCompact p.closedSquare := isCompact_Icc.prod isCompact_Icc

/-- **The closed square is the closure of `Ω`.** -/
theorem closure_square : closure p.square = p.closedSquare := by
  rw [square, closure_prod_eq, closure_Ioo p.one_lt_b.ne, closedSquare]

/-- **`Γ` is the frontier of `Ω`.** -/
theorem frontier_square : frontier p.square = p.boundary := by
  rw [frontier, p.closure_square, p.isOpen_square.interior_eq, boundary]

theorem isCompact_boundary : IsCompact p.boundary :=
  p.isCompact_closedSquare.of_isClosed_subset
    (by rw [← p.frontier_square]; exact isClosed_frontier) sdiff_subset

theorem closedSquare_subset_pos {z : ℝ × ℝ} (hz : z ∈ p.closedSquare) : 0 < z.1 ∧ 0 < z.2 :=
  ⟨one_pos.trans_le hz.1.1, one_pos.trans_le hz.2.1⟩

/-- **Boundary points off the corners lie on the open sides.** Every point of `Γ` other than its
four corners lies on one of the four open sides `Γ₁`, …, `Γ₄`. -/
theorem mem_edges_of_mem_boundary {σ : ℝ × ℝ} (hσ : σ ∈ p.boundary)
    (hc : σ ∉ ({(1, 1), (1, p.b), (p.b, 1), (p.b, p.b)} : Set (ℝ × ℝ))) :
    σ ∈ p.edge₁ ∪ p.edge₂ ∪ p.edge₃ ∪ p.edge₄ := by
  obtain ⟨x, θ⟩ := σ
  obtain ⟨⟨⟨hx1, hxb⟩, hθ1, hθb⟩, hnot⟩ := hσ
  simp only [square, mem_prod, mem_Ioo, not_and_or, not_lt] at hnot
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at hc
  obtain ⟨h11, h1b, hb1, hbb⟩ := hc
  simp only [edge₁, edge₂, edge₃, edge₄, mem_union, mem_prod, mem_singleton_iff, mem_Ioo]
  rcases hnot with (h | h) | (h | h)
  · have hx : x = 1 := le_antisymm h hx1
    have h1 : θ ≠ 1 := h11 hx
    have h2 : θ ≠ p.b := h1b hx
    left; left; left
    exact ⟨hx, lt_of_le_of_ne hθ1 (Ne.symm h1), lt_of_le_of_ne hθb h2⟩
  · have hx : x = p.b := le_antisymm hxb h
    have h1 : θ ≠ 1 := hb1 hx
    have h2 : θ ≠ p.b := hbb hx
    left; right
    exact ⟨hx, lt_of_le_of_ne hθ1 (Ne.symm h1), lt_of_le_of_ne hθb h2⟩
  · have hθ : θ = 1 := le_antisymm h hθ1
    have h1 : x ≠ 1 := fun hx => h11 hx hθ
    have h2 : x ≠ p.b := fun hx => hb1 hx hθ
    right
    exact ⟨⟨lt_of_le_of_ne hx1 (Ne.symm h1), lt_of_le_of_ne hxb h2⟩, hθ⟩
  · have hθ : θ = p.b := le_antisymm hθb h
    have h1 : x ≠ 1 := fun hx => h1b hx hθ
    have h2 : x ≠ p.b := fun hx => hbb hx hθ
    left; left; right
    exact ⟨⟨lt_of_le_of_ne hx1 (Ne.symm h1), lt_of_le_of_ne hxb h2⟩, hθ⟩

/-! ### Inward pointing of the field on the boundary -/

/-- **Inflow through the left side.** On `Γ₁ = {1} × (1, b)`, where `ν = (-1, 0)` by the
definition of `Params.outwardNormal`, `-G · ν = a log θ`. -/
theorem inflowSpeed_of_mem_edge₁ {σ : ℝ × ℝ} (hσ : σ ∈ p.edge₁) :
    p.inflowSpeed σ = p.a * Real.log σ.2 := by
  obtain ⟨x, θ⟩ := σ
  obtain ⟨hx, -⟩ := hσ
  simp only [mem_singleton_iff] at hx
  subst hx
  simp [inflowSpeed, outwardNormal, G]

/-- **Inflow through the top side.** On `Γ₂ = (1, b) × {b}`, where `ν = (0, 1)` by the
definition of `Params.outwardNormal`, `-G · ν = d b x ^ (2 / 3) - c x`. -/
theorem inflowSpeed_of_mem_edge₂ {σ : ℝ × ℝ} (hσ : σ ∈ p.edge₂) :
    p.inflowSpeed σ = p.d * p.b * σ.1 ^ ((2 : ℝ) / 3) - p.c * σ.1 := by
  obtain ⟨x, θ⟩ := σ
  obtain ⟨⟨hx1, hxb⟩, hθ⟩ := hσ
  simp only [mem_singleton_iff] at hθ
  subst hθ
  have h1 : x ≠ 1 := hx1.ne'
  have h2 : x ≠ p.b := hxb.ne
  have h3 : p.b ≠ 1 := p.one_lt_b.ne'
  simp only [inflowSpeed, outwardNormal, G, h1, h2, h3, ite_false]
  ring

/-- **Inflow through the right side.** On `Γ₃ = {b} × (1, b)`, where `ν = (1, 0)` by the
definition of `Params.outwardNormal`, `-G · ν = -a b log (θ / b)`. -/
theorem inflowSpeed_of_mem_edge₃ {σ : ℝ × ℝ} (hσ : σ ∈ p.edge₃) :
    p.inflowSpeed σ = -(p.a * p.b * Real.log (σ.2 / p.b)) := by
  obtain ⟨x, θ⟩ := σ
  obtain ⟨hx, -⟩ := hσ
  simp only [mem_singleton_iff] at hx
  subst hx
  have h3 : p.b ≠ 1 := p.one_lt_b.ne'
  simp only [inflowSpeed, outwardNormal, G, h3, ite_false, ite_true]
  ring

/-- **Inflow through the bottom side.** On `Γ₄ = (1, b) × {1}`, where `ν = (0, -1)` by the
definition of `Params.outwardNormal`, `-G · ν = c x - d x ^ (2 / 3)`. -/
theorem inflowSpeed_of_mem_edge₄ {σ : ℝ × ℝ} (hσ : σ ∈ p.edge₄) :
    p.inflowSpeed σ = p.c * σ.1 - p.d * σ.1 ^ ((2 : ℝ) / 3) := by
  obtain ⟨x, θ⟩ := σ
  obtain ⟨⟨hx1, hxb⟩, hθ⟩ := hσ
  simp only [mem_singleton_iff] at hθ
  subst hθ
  have h1 : x ≠ 1 := hx1.ne'
  have h2 : x ≠ p.b := hxb.ne
  simp only [inflowSpeed, outwardNormal, G, h1, h2, ite_false, ite_true]
  ring

private theorem rpow_two_thirds_le {x : ℝ} (hx : 1 ≤ x) : x ^ ((2 : ℝ) / 3) ≤ x := by
  simpa using Real.rpow_le_rpow_of_exponent_le hx (show (2 : ℝ) / 3 ≤ 1 by norm_num)

private theorem mul_rpow_split {x : ℝ} (hx : 0 < x) :
    x = x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_add hx]; norm_num

/-- **The Hahnfeldt field points strictly inward on the sides of the square.** At every point
`σ` of `Γ` other than the four corners, `-G(σ) · ν(σ) > 0`: every open side of `Γ` is an inflow
boundary. (At the corner `(b, b)` the field vanishes, `Params.G_corner`.)

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1 (the field points inward along `Γ*`) and
Section 2.2. -/
theorem inflowSpeed_pos {σ : ℝ × ℝ} (hσ : σ ∈ p.boundary)
    (hc : σ ∉ ({(1, 1), (1, p.b), (p.b, 1), (p.b, p.b)} : Set (ℝ × ℝ))) :
    0 < p.inflowSpeed σ := by
  rcases p.mem_edges_of_mem_boundary hσ hc with ((h | h) | h) | h
  · rw [p.inflowSpeed_of_mem_edge₁ h]
    exact mul_pos p.a_pos (Real.log_pos h.2.1)
  · rw [p.inflowSpeed_of_mem_edge₂ h, p.d_mul_b]
    obtain ⟨⟨hx1, hxb⟩, -⟩ := h
    have hx0 : 0 < σ.1 := one_pos.trans hx1
    have hlt : σ.1 ^ ((1 : ℝ) / 3) < p.b ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hx0.le hxb (by norm_num)
    have hq : 0 < σ.1 ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
    have hsplit : p.c * σ.1 = σ.1 ^ ((1 : ℝ) / 3) * (p.c * σ.1 ^ ((2 : ℝ) / 3)) := by
      conv_lhs => rw [mul_rpow_split hx0]
      ring
    have := mul_lt_mul_of_pos_right hlt (mul_pos p.c_pos hq)
    linarith
  · rw [p.inflowSpeed_of_mem_edge₃ h]
    obtain ⟨-, hθ1, hθb⟩ := h
    have hlog : Real.log (σ.2 / p.b) < 0 :=
      Real.log_neg (div_pos (one_pos.trans hθ1) p.b_pos) ((div_lt_one p.b_pos).2 hθb)
    have := mul_pos p.a_pos p.b_pos
    nlinarith
  · rw [p.inflowSpeed_of_mem_edge₄ h]
    obtain ⟨⟨hx1, -⟩, -⟩ := h
    have hle := rpow_two_thirds_le hx1.le
    have := p.d_lt_c
    nlinarith [p.d_pos]

/-! ### Derivative, divergence and linearization -/

/-- **Jacobian matrix of the Hahnfeldt field.** At `(x, θ)` it is
`[[a (log (θ / x) - 1), a x / θ], [c - (2 / 3) d θ x ^ (-1 / 3), -d x ^ (2 / 3)]]`, acting on
`(v₁, v₂)` by `(J₁₁ v₁ + J₁₂ v₂, J₂₁ v₁ + J₂₂ v₂)`. -/
noncomputable def jacobian (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((p.a * (Real.log (z.2 / z.1) - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (p.a * z.1 / z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((p.c - 2 / 3 * p.d * z.2 * z.1 ^ (-(1 : ℝ) / 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(p.d * z.1 ^ ((2 : ℝ) / 3))) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem jacobian_apply (z v : ℝ × ℝ) :
    p.jacobian z v =
      (p.a * (Real.log (z.2 / z.1) - 1) * v.1 + p.a * z.1 / z.2 * v.2,
        (p.c - 2 / 3 * p.d * z.2 * z.1 ^ (-(1 : ℝ) / 3)) * v.1 +
          -(p.d * z.1 ^ ((2 : ℝ) / 3)) * v.2) := by
  simp [jacobian, smul_eq_mul]

private theorem eventuallyEq_G {z : ℝ × ℝ} (hx : 0 < z.1) (hθ : 0 < z.2) :
    p.G =ᶠ[𝓝 z] fun w => (p.a * w.1 * (Real.log w.2 - Real.log w.1),
      p.c * w.1 - p.d * w.2 * w.1 ^ ((2 : ℝ) / 3)) := by
  filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds hx,
    (continuous_snd.isOpen_preimage _ isOpen_Ioi).mem_nhds hθ] with w hw1 hw2
  simp only [mem_preimage, mem_Ioi] at hw1 hw2
  simp only [G, Real.log_div hw2.ne' hw1.ne']

/-- **Derivative of the Hahnfeldt field.** On the open positive quadrant, `G` is differentiable
with derivative `Params.jacobian`. -/
theorem hasFDerivAt_G {z : ℝ × ℝ} (hx : 0 < z.1) (hθ : 0 < z.2) :
    HasFDerivAt p.G (p.jacobian z) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hA := ((h1.const_mul p.a).mul ((h2.log hθ.ne').sub (h1.log hx.ne')))
  have hB := (h1.const_mul p.c).sub ((h2.const_mul p.d).mul (h1.rpow_const (p := (2 : ℝ) / 3)
    (Or.inl hx.ne')))
  refine ((hA.prodMk hB).congr_of_eventuallyEq (p.eventuallyEq_G hx hθ)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [jacobian_apply]
  have hpow : z.1 ^ ((2 : ℝ) / 3 - 1) = z.1 ^ (-(1 : ℝ) / 3) := by norm_num
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_add,
    FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, hpow, Real.log_div hθ.ne' hx.ne', Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · ring

/-- **The divergence of the Hahnfeldt field is the trace of its Jacobian.** On the open positive
quadrant, the trace of the derivative of `G` is `div G(x, θ) = a (log (θ / x) - 1) - d x ^ (2 / 3)`.

Source: S. Benzekry, arXiv:1009.2863 (2010), proof of Proposition 2.1 (`∂_τ J_Φ = trace (DG) J_Φ =
div (G) J_Φ`). -/
theorem divergence_G {z : ℝ × ℝ} (hx : 0 < z.1) (hθ : 0 < z.2) :
    (fderiv ℝ p.G z (1, 0)).1 + (fderiv ℝ p.G z (0, 1)).2 = p.divG z := by
  rw [(p.hasFDerivAt_G hx hθ).fderiv, jacobian_apply, jacobian_apply, divG]
  ring

/-- **Linearization at the stationary corner.** The linear map with matrix
`[[-a, a], [c / 3, -c]]`, i.e. `(v₁, v₂) ↦ (-a v₁ + a v₂, (c / 3) v₁ - c v₂)`. -/
noncomputable def cornerLinearization : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-p.a) • ContinuousLinearMap.fst ℝ ℝ ℝ + p.a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((p.c / 3) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-p.c) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem cornerLinearization_apply (v : ℝ × ℝ) :
    p.cornerLinearization v = (-p.a * v.1 + p.a * v.2, p.c / 3 * v.1 + -p.c * v.2) := by
  simp [cornerLinearization, smul_eq_mul]

/-- **Derivative of G at the stationary corner.** The derivative of the Hahnfeldt field `G` at
`(b, b)` is its linearization there, the linear map with matrix `[[-a, a], [c / 3, -c]]`. -/
theorem hasFDerivAt_G_corner : HasFDerivAt p.G p.cornerLinearization (p.b, p.b) := by
  refine (p.hasFDerivAt_G p.b_pos p.b_pos).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [jacobian_apply, cornerLinearization_apply]
  have hb := p.b_pos
  have hmul : p.b * p.b ^ (-(1 : ℝ) / 3) = p.c / p.d := by
    rw [← p.b_rpow_two_thirds]
    conv_lhs => arg 1; rw [← Real.rpow_one p.b]
    rw [← Real.rpow_add hb]; norm_num
  simp only [div_self hb.ne', Real.log_one, Prod.mk.injEq]
  rw [p.b_rpow_two_thirds]
  constructor
  · field_simp
    ring
  · have : 2 / 3 * p.d * p.b * p.b ^ (-(1 : ℝ) / 3) = 2 / 3 * p.d * (p.c / p.d) := by
      rw [← hmul]; ring
    rw [this]
    field_simp [p.d_pos.ne']
    ring

/-- **Discriminant of the corner linearization.** `a² + c² - (2 / 3) a c`, the discriminant of
the characteristic polynomial `μ² + (a + c) μ + (2 / 3) a c`. -/
noncomputable def cornerDiscriminant : ℝ := p.a ^ 2 + p.c ^ 2 - 2 / 3 * p.a * p.c

private theorem cornerDiscriminant_pos : 0 < p.cornerDiscriminant := by
  unfold cornerDiscriminant
  nlinarith [sq_nonneg (p.a - p.c), p.a_pos, p.c_pos, mul_pos p.a_pos p.c_pos]

/-- **Fast eigenvalue at the stationary corner.**
`μ₋ = (-(a + c) - √(a² + c² - (2 / 3) a c)) / 2`. -/
noncomputable def cornerEigenvalueFast : ℝ := (-(p.a + p.c) - √p.cornerDiscriminant) / 2

/-- **Slow eigenvalue at the stationary corner.**
`μ₊ = (-(a + c) + √(a² + c² - (2 / 3) a c)) / 2`. -/
noncomputable def cornerEigenvalueSlow : ℝ := (-(p.a + p.c) + √p.cornerDiscriminant) / 2

/-- **Spectrum of the linearization at `(b, b)`.** A real `μ` is an eigenvalue of the
linearization `[[-a, a], [c / 3, -c]]` of `G` at the stationary corner exactly when `μ = μ₊` or
`μ = μ₋`, i.e. one of the roots `μ± = (-(a + c) ± √(a² + c² - (2 / 3) a c)) / 2` of
`μ² + (a + c) μ + (2 / 3) a c`. -/
theorem cornerLinearization_eigenvalue_iff (μ : ℝ) :
    (∃ v : ℝ × ℝ, v ≠ 0 ∧ p.cornerLinearization v = μ • v) ↔
      μ = p.cornerEigenvalueSlow ∨ μ = p.cornerEigenvalueFast := by
  have hdisc : discrim 1 (p.a + p.c) (2 / 3 * p.a * p.c) =
      √p.cornerDiscriminant * √p.cornerDiscriminant := by
    rw [Real.mul_self_sqrt p.cornerDiscriminant_pos.le, discrim, cornerDiscriminant]; ring
  have hquad := quadratic_eq_zero_iff (one_ne_zero) hdisc μ
  simp only [one_mul, mul_one] at hquad
  have hchar : (∃ v : ℝ × ℝ, v ≠ 0 ∧ p.cornerLinearization v = μ • v) ↔
      μ * μ + (p.a + p.c) * μ + 2 / 3 * p.a * p.c = 0 := by
    constructor
    · rintro ⟨⟨v₁, v₂⟩, hv, heq⟩
      rw [cornerLinearization_apply] at heq
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at heq
      obtain ⟨e1, e2⟩ := heq
      have hD1 : (μ * μ + (p.a + p.c) * μ + 2 / 3 * p.a * p.c) * v₁ = 0 := by
        linear_combination (-(p.c + μ)) * e1 - p.a * e2
      have hD2 : (μ * μ + (p.a + p.c) * μ + 2 / 3 * p.a * p.c) * v₂ = 0 := by
        linear_combination (-(p.c / 3)) * e1 - (p.a + μ) * e2
      by_contra hne
      have h1 : v₁ = 0 := (mul_eq_zero.1 hD1).resolve_left hne
      have h2 : v₂ = 0 := (mul_eq_zero.1 hD2).resolve_left hne
      exact hv (by simp [h1, h2])
    · intro h
      refine ⟨(p.a, p.a + μ), fun h0 => p.a_pos.ne' (congrArg Prod.fst h0), ?_⟩
      rw [cornerLinearization_apply]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      constructor
      · ring
      · linear_combination (-1 : ℝ) * h
  rw [hchar, hquad, cornerEigenvalueSlow, cornerEigenvalueFast]

/-- **The stationary corner is a stable node.** The two eigenvalues of the linearization at
`(b, b)` are real, distinct and negative: `μ₋ < μ₊ < 0`. -/
theorem cornerEigenvalue_neg :
    p.cornerEigenvalueFast < p.cornerEigenvalueSlow ∧ p.cornerEigenvalueSlow < 0 := by
  have hpos := p.cornerDiscriminant_pos
  have hs : 0 < √p.cornerDiscriminant := Real.sqrt_pos.2 hpos
  have hlt : √p.cornerDiscriminant < p.a + p.c := by
    rw [Real.sqrt_lt' (by linarith [p.a_pos, p.c_pos]), cornerDiscriminant]
    nlinarith [mul_pos p.a_pos p.c_pos]
  constructor
  · unfold cornerEigenvalueFast cornerEigenvalueSlow; linarith
  · unfold cornerEigenvalueSlow; linarith

end Params

end Domains.Biology.CancerGenomics.HahnfeldtAngiogenesis

end

/-! ### The forward flow on the closed square -/

public section

namespace Domains.Biology.CancerGenomics.HahnfeldtAngiogenesis

namespace Params

variable (p : Params)

/-- The projection of the plane onto the closed square. -/
private noncomputable def clamp (z : ℝ × ℝ) : ℝ × ℝ :=
  (max 1 (min p.b z.1), max 1 (min p.b z.2))

private theorem clamp_mem (z : ℝ × ℝ) : p.clamp z ∈ p.closedSquare :=
  ⟨⟨le_max_left _ _, max_le p.one_lt_b.le (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le p.one_lt_b.le (min_le_left _ _)⟩⟩

private theorem clamp_of_mem {z : ℝ × ℝ} (hz : z ∈ p.closedSquare) : p.clamp z = z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  ext
  · simp [clamp, min_eq_right h2, max_eq_right h1]
  · simp [clamp, min_eq_right h4, max_eq_right h3]

private theorem lipschitzWith_clamp : LipschitzWith 1 p.clamp := by
  have h1 : LipschitzWith 1 fun z : ℝ × ℝ => max 1 (min p.b z.1) :=
    (LipschitzWith.prod_fst.const_min p.b).const_max 1
  have h2 : LipschitzWith 1 fun z : ℝ × ℝ => max 1 (min p.b z.2) :=
    (LipschitzWith.prod_snd.const_min p.b).const_max 1
  change LipschitzWith 1 fun z : ℝ × ℝ => (max 1 (min p.b z.1), max 1 (min p.b z.2))
  simpa using h1.prodMk h2

private theorem contDiffOn_G : ContDiffOn ℝ 1 p.G p.closedSquare := by
  have hx : ∀ z ∈ p.closedSquare, z.1 ≠ 0 := fun z hz => (p.closedSquare_subset_pos hz).1.ne'
  have hθ : ∀ z ∈ p.closedSquare, z.2 / z.1 ≠ 0 := fun z hz =>
    (div_pos (p.closedSquare_subset_pos hz).2 (p.closedSquare_subset_pos hz).1).ne'
  have h1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => z.1) p.closedSquare := contDiffOn_fst
  have h2 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => z.2) p.closedSquare := contDiffOn_snd
  refine ContDiffOn.prodMk ?_ ?_
  · exact (contDiffOn_const.mul h1).mul ((h2.div h1 hx).log hθ)
  · exact (contDiffOn_const.mul h1).sub ((contDiffOn_const.mul h2).mul (h1.rpow_const_of_ne hx))

private theorem exists_lipschitzOnWith_G : ∃ K, LipschitzOnWith K p.G p.closedSquare :=
  p.contDiffOn_G.exists_lipschitzOnWith one_ne_zero ((convex_Icc _ _).prod (convex_Icc _ _))
    p.isCompact_closedSquare

/-- The field `G` composed with the projection onto the closed square. -/
private noncomputable def Gc (z : ℝ × ℝ) : ℝ × ℝ := p.G (p.clamp z)

private theorem exists_lipschitzWith_Gc : ∃ K, LipschitzWith K p.Gc := by
  obtain ⟨K, hK⟩ := p.exists_lipschitzOnWith_G
  refine ⟨K, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  calc dist (p.Gc z) (p.Gc w) ≤ K * dist (p.clamp z) (p.clamp w) :=
        hK.dist_le_mul _ (p.clamp_mem z) _ (p.clamp_mem w)
    _ ≤ K * dist z w := by
        gcongr
        simpa using p.lipschitzWith_clamp.dist_le_mul z w

private theorem exists_bound_Gc : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖p.Gc z‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    p.isCompact_closedSquare.exists_bound_of_continuousOn p.contDiffOn_G.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun z => (hC _ (p.clamp_mem z)).trans (le_max_left _ _)⟩

private theorem exists_solution (σ : ℝ × ℝ) (T : ℝ) (hT : 0 < T) :
    ∃ α : ℝ → ℝ × ℝ, α 0 = σ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt α (p.Gc (α t)) (Icc 0 T) t := by
  obtain ⟨K, hK⟩ := p.exists_lipschitzWith_Gc
  obtain ⟨M, hM0, hM⟩ := p.exists_bound_Gc
  have hPL : IsPicardLindelof (fun _ : ℝ => p.Gc) (tmin := 0) (tmax := T)
      ⟨0, left_mem_Icc.2 hT.le⟩ σ (Real.toNNReal (M * T)) 0 (Real.toNNReal M) K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ => ?_, ?_⟩
    · simpa [Real.coe_toNNReal _ hM0] using hM x
    · simp [Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ (mul_nonneg hM0 hT.le),
        max_eq_left hT.le]
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A solution of the projected field on `[0, n + 1]`. -/
private noncomputable def sol (σ : ℝ × ℝ) (n : ℕ) : ℝ → ℝ × ℝ :=
  Classical.choose (p.exists_solution σ (n + 1) (by positivity))

private theorem sol_zero (σ : ℝ × ℝ) (n : ℕ) : p.sol σ n 0 = σ :=
  (Classical.choose_spec (p.exists_solution σ (n + 1) (by positivity))).1

private theorem sol_deriv (σ : ℝ × ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 ((n : ℝ) + 1)) :
    HasDerivWithinAt (p.sol σ n) (p.Gc (p.sol σ n t)) (Icc 0 ((n : ℝ) + 1)) t :=
  (Classical.choose_spec (p.exists_solution σ (n + 1) (by positivity))).2 t ht

private theorem sol_continuousOn (σ : ℝ × ℝ) (n : ℕ) :
    ContinuousOn (p.sol σ n) (Icc 0 ((n : ℝ) + 1)) :=
  fun _ ht => (p.sol_deriv σ n ht).continuousWithinAt

private theorem sol_deriv_Ici (σ : ℝ × ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ico 0 ((n : ℝ) + 1)) :
    HasDerivWithinAt (p.sol σ n) (p.Gc (p.sol σ n t)) (Ici t) t :=
  (p.sol_deriv σ n (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))

private theorem sol_eqOn (σ : ℝ × ℝ) {n m : ℕ} (hnm : n ≤ m) :
    EqOn (p.sol σ n) (p.sol σ m) (Icc 0 ((n : ℝ) + 1)) := by
  obtain ⟨K, hK⟩ := p.exists_lipschitzWith_Gc
  have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
  refine ODE_solution_unique (v := fun _ => p.Gc) (K := K) (fun _ => hK)
    (p.sol_continuousOn σ n) (fun t ht => p.sol_deriv_Ici σ n ht)
    ((p.sol_continuousOn σ m).mono (Icc_subset_Icc le_rfl hnm'))
    (fun t ht => p.sol_deriv_Ici σ m ⟨ht.1, ht.2.trans_le hnm'⟩) ?_
  rw [p.sol_zero, p.sol_zero]

/-- The glued solution of the projected field, defined for times `t ≥ 0`. -/
private noncomputable def flowAux (σ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := p.sol σ ⌈t⌉₊ t

private theorem flowAux_eq_sol (σ : ℝ × ℝ) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 ((n : ℝ) + 1)) :
    p.flowAux σ s = p.sol σ n s := by
  unfold flowAux
  rcases le_total ⌈s⌉₊ n with h | h
  · exact p.sol_eqOn σ h ⟨hs.1, (Nat.le_ceil s).trans (by linarith)⟩
  · exact (p.sol_eqOn σ h hs).symm

private theorem flowAux_zero (σ : ℝ × ℝ) : p.flowAux σ 0 = σ := by
  simp [flowAux, sol_zero]

private theorem hasDerivWithinAt_flowAux (σ : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (p.flowAux σ) (p.Gc (p.flowAux σ t)) (Ici 0) t := by
  set n := ⌈t⌉₊
  have htn : t < (n : ℝ) + 1 := (Nat.le_ceil t).trans_lt (by linarith)
  have hmem : Icc 0 ((n : ℝ) + 1) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds htn)
  have heq : p.flowAux σ =ᶠ[𝓝[Ici 0] t] p.sol σ n := by
    filter_upwards [hmem] with s hs using p.flowAux_eq_sol σ n hs
  have htmem : t ∈ Icc 0 ((n : ℝ) + 1) := ⟨ht, htn.le⟩
  rw [p.flowAux_eq_sol σ n htmem]
  exact ((p.sol_deriv σ n htmem).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq heq
    (p.flowAux_eq_sol σ n htmem)

private theorem continuousOn_flowAux (σ : ℝ × ℝ) : ContinuousOn (p.flowAux σ) (Ici 0) :=
  fun _ ht => (p.hasDerivWithinAt_flowAux σ ht).continuousWithinAt

private theorem hasDerivAt_flowAux (σ : ℝ × ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (p.flowAux σ) (p.Gc (p.flowAux σ t)) t :=
  (p.hasDerivWithinAt_flowAux σ ht.le).hasDerivAt (Ici_mem_nhds ht)

private theorem dist_flowAux_le {K : NNReal} (hK : LipschitzWith K p.Gc) (σ σ' : ℝ × ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (p.flowAux σ t) (p.flowAux σ' t) ≤ dist σ σ' * Real.exp (K * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => p.Gc) (K := K) (fun _ => hK)
    ((p.continuousOn_flowAux σ).mono Icc_subset_Ici_self)
    (fun s hs => (p.hasDerivWithinAt_flowAux σ hs.1).mono (Ici_subset_Ici.2 hs.1))
    ((p.continuousOn_flowAux σ').mono Icc_subset_Ici_self)
    (fun s hs => (p.hasDerivWithinAt_flowAux σ' hs.1).mono (Ici_subset_Ici.2 hs.1))
    (le_of_eq (by rw [p.flowAux_zero, p.flowAux_zero])) t ⟨ht, le_rfl⟩
  simpa using h

/-- If `f ≥ c` at time `0` and `f' ≥ 0` whenever `f < c`, then `f ≥ c` for all `t ≥ 0`. -/
private theorem le_of_deriv_nonneg_below {f f' : ℝ → ℝ} {c : ℝ} (hf0 : c ≤ f 0)
    (hcont : ContinuousOn f (Ici 0)) (hderiv : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hsign : ∀ t, 0 < t → f t < c → 0 ≤ f' t) : ∀ t, 0 ≤ t → c ≤ f t := by
  intro t₁ ht₁
  by_contra hlt
  push Not at hlt
  set S : Set ℝ := Icc 0 t₁ ∩ f ⁻¹' Ici c with hSdef
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁⟩, hf0⟩
  have hSbdd : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
  have hScl : IsClosed S :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ht₀S : sSup S ∈ S := hScl.csSup_mem ⟨0, hS0⟩ hSbdd
  have ht₀lt : sSup S < t₁ := by
    refine lt_of_le_of_ne ht₀S.1.2 fun h => ?_
    have := ht₀S.2
    rw [h] at this
    exact absurd this (not_le.2 hlt)
  have hbelow : ∀ s ∈ Ioc (sSup S) t₁, f s < c := fun s hs => by
    by_contra h
    push Not at h
    have : s ≤ sSup S := le_csSup hSbdd ⟨⟨ht₀S.1.1.trans hs.1.le, hs.2⟩, h⟩
    linarith [hs.1]
  have hmono : MonotoneOn f (Icc (sSup S) t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
      (hcont.mono fun s hs => le_trans ht₀S.1.1 hs.1) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (hderiv x (lt_of_le_of_lt ht₀S.1.1 hx.1)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact hsign x (lt_of_le_of_lt ht₀S.1.1 hx.1) (hbelow x ⟨hx.1, hx.2.le⟩)
  have := hmono ⟨le_rfl, ht₀lt.le⟩ ⟨ht₀lt.le, le_rfl⟩ ht₀lt.le
  have h2 : c ≤ f (sSup S) := ht₀S.2
  linarith

private theorem Gc_fst_nonneg {z : ℝ × ℝ} (hz : z.1 < 1) : 0 ≤ (p.Gc z).1 := by
  have hm := p.clamp_mem z
  have h1 : (p.clamp z).1 = 1 := by simp [clamp, min_eq_right (hz.le.trans p.one_lt_b.le), hz.le]
  simp only [Gc, G, h1, mul_one, div_one]
  exact mul_nonneg p.a_pos.le (Real.log_nonneg hm.2.1)

private theorem Gc_fst_nonpos {z : ℝ × ℝ} (hz : p.b < z.1) : (p.Gc z).1 ≤ 0 := by
  have hm := p.clamp_mem z
  have h1 : (p.clamp z).1 = p.b := by
    simp [clamp, min_eq_left hz.le, max_eq_right p.one_lt_b.le]
  simp only [Gc, G, h1]
  have hlog : Real.log ((p.clamp z).2 / p.b) ≤ 0 :=
    Real.log_nonpos (div_nonneg (zero_le_one.trans hm.2.1) p.b_pos.le)
      ((div_le_one p.b_pos).2 hm.2.2)
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos p.a_pos p.b_pos).le hlog

private theorem Gc_snd_nonneg {z : ℝ × ℝ} (hz : z.2 < 1) : 0 ≤ (p.Gc z).2 := by
  have hm := p.clamp_mem z
  have h1 : (p.clamp z).2 = 1 := by simp [clamp, min_eq_right (hz.le.trans p.one_lt_b.le), hz.le]
  simp only [Gc, G, h1, mul_one]
  have hle := rpow_two_thirds_le hm.1.1
  have hx := hm.1.1
  nlinarith [p.d_lt_c, p.d_pos]

private theorem Gc_snd_nonpos {z : ℝ × ℝ} (hz : p.b < z.2) : (p.Gc z).2 ≤ 0 := by
  have hm := p.clamp_mem z
  have h1 : (p.clamp z).2 = p.b := by
    simp [clamp, min_eq_left hz.le, max_eq_right p.one_lt_b.le]
  simp only [Gc, G, h1]
  set x := (p.clamp z).1
  have hx0 : 0 < x := one_pos.trans_le hm.1.1
  have hle : x ^ ((1 : ℝ) / 3) ≤ p.b ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hx0.le hm.1.2 (by norm_num)
  have hq : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hsplit : p.c * x = x ^ ((1 : ℝ) / 3) * (p.c * x ^ ((2 : ℝ) / 3)) := by
    conv_lhs => rw [mul_rpow_split hx0]
    ring
  have h := mul_le_mul_of_nonneg_right hle (mul_pos p.c_pos hq).le
  have hdb := p.d_mul_b
  have : p.d * p.b * x ^ ((2 : ℝ) / 3) = p.b ^ ((1 : ℝ) / 3) * (p.c * x ^ ((2 : ℝ) / 3)) := by
    rw [hdb]; ring
  linarith

private theorem flowAux_mem (σ : ℝ × ℝ) (hσ : σ ∈ p.closedSquare) {t : ℝ} (ht : 0 ≤ t) :
    p.flowAux σ t ∈ p.closedSquare := by
  have hc := p.continuousOn_flowAux σ
  have hfst : ∀ s, 0 < s → HasDerivAt (fun s => (p.flowAux σ s).1) (p.Gc (p.flowAux σ s)).1 s :=
    fun s hs => (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p.flowAux σ s)).comp_hasDerivAt
      s (p.hasDerivAt_flowAux σ hs)
  have hsnd : ∀ s, 0 < s → HasDerivAt (fun s => (p.flowAux σ s).2) (p.Gc (p.flowAux σ s)).2 s :=
    fun s hs => (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p.flowAux σ s)).comp_hasDerivAt
      s (p.hasDerivAt_flowAux σ hs)
  have hc1 : ContinuousOn (fun s => (p.flowAux σ s).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hc
  have hc2 : ContinuousOn (fun s => (p.flowAux σ s).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hc
  obtain ⟨⟨hx1, hxb⟩, hθ1, hθb⟩ := hσ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_of_deriv_nonneg_below (by rw [p.flowAux_zero]; exact hx1) hc1 hfst
      (fun s _ hs => p.Gc_fst_nonneg hs) t ht
  · have := le_of_deriv_nonneg_below (c := -p.b) (f := fun s => -(p.flowAux σ s).1)
      (by simp [p.flowAux_zero, hxb]) hc1.neg (fun s hs => (hfst s hs).neg)
      (fun s _ hs => by
        have hs' : -(p.flowAux σ s).1 < -p.b := hs
        have := p.Gc_fst_nonpos (z := p.flowAux σ s) (by linarith)
        linarith) t ht
    have h' : -p.b ≤ -(p.flowAux σ t).1 := this
    linarith
  · exact le_of_deriv_nonneg_below (by rw [p.flowAux_zero]; exact hθ1) hc2 hsnd
      (fun s _ hs => p.Gc_snd_nonneg hs) t ht
  · have := le_of_deriv_nonneg_below (c := -p.b) (f := fun s => -(p.flowAux σ s).2)
      (by simp [p.flowAux_zero, hθb]) hc2.neg (fun s hs => (hsnd s hs).neg)
      (fun s _ hs => by
        have hs' : -(p.flowAux σ s).2 < -p.b := hs
        have := p.Gc_snd_nonpos (z := p.flowAux σ s) (by linarith)
        linarith) t ht
    have h' : -p.b ≤ -(p.flowAux σ t).2 := this
    linarith

/-- **Forward flow of the Hahnfeldt field.** For `σ` in the closed square `[1, b]²` and `τ ≥ 0`,
`flow τ σ = Φ_τ(σ)` is the value at time `τ` of the solution of `X' = G(X)`, `X(0) = σ`, which
exists for all `τ ≥ 0`, stays in the closed square (`Params.flow_mem_closedSquare`) and is unique
(`Params.eqOn_flow`). For `τ ≤ 0` the value is `σ`. For `σ` outside the closed square the value
is that of the flow of `G ∘ π`, where `π` projects the plane onto the closed square.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Φ`. -/
noncomputable def flow (τ : ℝ) (σ : ℝ × ℝ) : ℝ × ℝ := p.flowAux σ (max τ 0)

theorem flow_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (σ : ℝ × ℝ) : p.flow τ σ = σ := by
  simp [flow, max_eq_right hτ, flowAux_zero]

theorem flow_zero (σ : ℝ × ℝ) : p.flow 0 σ = σ := p.flow_of_nonpos le_rfl σ

private theorem flow_eq_flowAux {τ : ℝ} (hτ : 0 ≤ τ) (σ : ℝ × ℝ) :
    p.flow τ σ = p.flowAux σ τ := by
  simp [flow, max_eq_left hτ]

/-- **Forward invariance of the angiogenic square.** The flow of `G` started in the closed square
`[1, b]²` stays in it for all times.

Source: S. Benzekry, arXiv:1009.2863 (2010), Sections 2.1 and 2.2 (the field points inward along
`Γ*`). -/
theorem flow_mem_closedSquare {σ : ℝ × ℝ} (hσ : σ ∈ p.closedSquare) (τ : ℝ) :
    p.flow τ σ ∈ p.closedSquare := by
  rcases le_total τ 0 with hτ | hτ
  · rwa [p.flow_of_nonpos hτ]
  · rw [p.flow_eq_flowAux hτ]; exact p.flowAux_mem σ hσ hτ

/-- **The flow solves the Hahnfeldt system.** For `σ` in the closed square and `τ ≥ 0`,
`τ ↦ Φ_τ(σ)` has right derivative `G(Φ_τ(σ))` (a two-sided derivative for `τ > 0`).

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Φ`. -/
theorem hasDerivWithinAt_flow {σ : ℝ × ℝ} (hσ : σ ∈ p.closedSquare) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (fun s => p.flow s σ) (p.G (p.flow τ σ)) (Ici 0) τ := by
  have h := p.hasDerivWithinAt_flowAux σ hτ
  rw [Gc, p.clamp_of_mem (p.flowAux_mem σ hσ hτ)] at h
  rw [p.flow_eq_flowAux hτ]
  refine h.congr_of_eventuallyEq ?_ (p.flow_eq_flowAux hτ σ)
  filter_upwards [self_mem_nhdsWithin] with s hs using p.flow_eq_flowAux hs σ

/-- **Uniqueness of the flow.** A curve `γ` that starts at `σ` in the closed square, stays in
the closed square on `[0, T)`, is continuous on `[0, T]` and has right derivative `G(γ(t))` on
`[0, T)` coincides with `t ↦ Φ_t(σ)` on `[0, T]`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Section 2.1 (uniqueness by the Cauchy–Lipschitz
theorem). -/
theorem eqOn_flow {σ : ℝ × ℝ} (hσ : σ ∈ p.closedSquare) {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγc : ContinuousOn γ (Icc 0 T))
    (hγd : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (p.G (γ t)) (Ici t) t)
    (hγm : ∀ t ∈ Ico 0 T, γ t ∈ p.closedSquare) (hγ0 : γ 0 = σ) :
    EqOn γ (fun t => p.flow t σ) (Icc 0 T) := by
  obtain ⟨K, hK⟩ := p.exists_lipschitzOnWith_G
  have hcont : ContinuousOn (fun t => p.flow t σ) (Icc 0 T) := fun t ht =>
    (p.hasDerivWithinAt_flow hσ ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => p.G) (s := fun _ => p.closedSquare)
    (fun _ _ => hK) hγc hγd hγm hcont
    (fun t ht => (p.hasDerivWithinAt_flow hσ ht.1).mono (Ici_subset_Ici.2 ht.1))
    (fun t _ => p.flow_mem_closedSquare hσ t) ?_
  rw [hγ0, p.flow_zero]

/-- **The stationary corner is a fixed point of the flow.** `Φ_τ(b, b) = (b, b)` for every `τ`. -/
theorem flow_corner (τ : ℝ) : p.flow τ (p.b, p.b) = (p.b, p.b) := by
  have hmem : (p.b, p.b) ∈ p.closedSquare :=
    ⟨⟨p.one_lt_b.le, le_rfl⟩, p.one_lt_b.le, le_rfl⟩
  rcases le_total τ 0 with hτ | hτ
  · exact p.flow_of_nonpos hτ _
  · have h := p.eqOn_flow hmem (T := τ) (γ := fun _ => (p.b, p.b)) continuousOn_const
      (fun t _ => by rw [p.G_corner]; exact hasDerivWithinAt_const _ _ _)
      (fun _ _ => hmem) rfl ⟨hτ, le_rfl⟩
    exact h.symm

/-- **Continuity of the flow.** `(τ, σ) ↦ Φ_τ(σ)` is jointly continuous.

Source: S. Benzekry, arXiv:1009.2863 (2010), Proposition 2.1 (ii). -/
theorem continuous_flow : Continuous fun q : ℝ × (ℝ × ℝ) => p.flow q.1 q.2 := by
  obtain ⟨K, hK⟩ := p.exists_lipschitzWith_Gc
  have hR : ∀ R : ℝ, 0 ≤ R →
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ => p.flowAux q.1 q.2) (univ ×ˢ Icc 0 R) := by
    intro R hR
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ (Real.exp (K * R)).toNNReal
      (fun σ _ => (p.continuousOn_flowAux σ).mono Icc_subset_Ici_self) (fun t ht => ?_)
    refine LipschitzOnWith.of_dist_le_mul fun σ _ σ' _ => ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    calc dist (p.flowAux σ t) (p.flowAux σ' t) ≤ dist σ σ' * Real.exp (K * t) :=
          p.dist_flowAux_le hK σ σ' ht.1
      _ ≤ dist σ σ' * Real.exp (K * R) := by
          gcongr
          exact ht.2
      _ = Real.exp (K * R) * dist σ σ' := mul_comm _ _
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  set R := max q₀.1 0 + 1
  have hRc : Continuous fun q : ℝ × (ℝ × ℝ) => p.flowAux q.2 (min (max q.1 0) R) := by
    have hmap : Continuous fun q : ℝ × (ℝ × ℝ) => (q.2, min (max q.1 0) R) := by fun_prop
    refine (hR R (by positivity)).comp_continuous hmap fun q => ⟨mem_univ _, ?_, min_le_right _ _⟩
    exact le_min (le_max_right _ _) (by positivity)
  refine (hRc.continuousAt (x := q₀)).congr ?_
  have hq0 : q₀.1 < R := by linarith [le_max_left q₀.1 0]
  have hnhds : {q : ℝ × (ℝ × ℝ) | q.1 < R} ∈ 𝓝 q₀ :=
    (continuous_fst.isOpen_preimage _ isOpen_Iio).mem_nhds hq0
  filter_upwards [hnhds] with q hq
  have : min (max q.1 0) R = max q.1 0 :=
    min_eq_left (max_le hq.le (by positivity))
  simp only [flow, this]

/-- **Jacobian factor of the flow.** `|J_Φ(τ, σ)| = -G(σ) · ν(σ) exp (∫₀^τ div G(Φ_s(σ)) ds)`, the
expression (5) of the source for the absolute value of the Jacobian of `(τ, σ) ↦ Φ_τ(σ)` when `Γ`
is parametrized by arc length.

Source: S. Benzekry, arXiv:1009.2863 (2010), Proposition 2.1 (i), equation (5), and the proof of
Proposition 3.3. -/
noncomputable def jacobianAbs (τ : ℝ) (σ : ℝ × ℝ) : ℝ :=
  p.inflowSpeed σ * Real.exp (∫ s in (0 : ℝ)..τ, p.divG (p.flow s σ))

theorem jacobianAbs_zero (σ : ℝ × ℝ) : p.jacobianAbs 0 σ = p.inflowSpeed σ := by
  simp [jacobianAbs]

theorem jacobianAbs_pos {σ : ℝ × ℝ} (hσ : σ ∈ p.boundary)
    (hc : σ ∉ ({(1, 1), (1, p.b), (p.b, 1), (p.b, p.b)} : Set (ℝ × ℝ))) (τ : ℝ) :
    0 < p.jacobianAbs τ σ :=
  mul_pos (p.inflowSpeed_pos hσ hc) (Real.exp_pos _)

private theorem continuousAt_divG {z : ℝ × ℝ} (hx : 0 < z.1) (hθ : 0 < z.2) :
    ContinuousAt p.divG z := by
  unfold divG
  have h1 : ContinuousAt (fun w : ℝ × ℝ => Real.log (w.2 / w.1)) z :=
    (continuous_snd.continuousAt.div continuous_fst.continuousAt hx.ne').log
      (div_pos hθ hx).ne'
  have h2 : ContinuousAt (fun w : ℝ × ℝ => w.1 ^ ((2 : ℝ) / 3)) z :=
    continuous_fst.continuousAt.rpow_const (Or.inl hx.ne')
  exact (continuousAt_const.mul (h1.sub continuousAt_const)).sub (continuousAt_const.mul h2)

/-- **Liouville's formula for the Jacobian factor.** For `σ` in the closed square,
`∂_τ |J_Φ(τ, σ)| = div G(Φ_τ(σ)) |J_Φ(τ, σ)|`.

Source: S. Benzekry, arXiv:1009.2863 (2010), proof of Proposition 2.1 and Remark 9. -/
theorem hasDerivAt_jacobianAbs {σ : ℝ × ℝ} (hσ : σ ∈ p.closedSquare) (τ : ℝ) :
    HasDerivAt (fun τ => p.jacobianAbs τ σ) (p.divG (p.flow τ σ) * p.jacobianAbs τ σ) τ := by
  have hfl : Continuous fun s => p.flow s σ :=
    p.continuous_flow.comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous fun s => p.divG (p.flow s σ) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hm := p.flow_mem_closedSquare hσ s
    exact ContinuousAt.comp (g := p.divG) (f := fun s => p.flow s σ)
      (p.continuousAt_divG (p.closedSquare_subset_pos hm).1 (p.closedSquare_subset_pos hm).2)
      hfl.continuousAt
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 τ)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h := (hint.exp).const_mul (p.inflowSpeed σ)
  unfold jacobianAbs
  convert h using 1
  ring

end Params

end Domains.Biology.CancerGenomics.HahnfeldtAngiogenesis

end
