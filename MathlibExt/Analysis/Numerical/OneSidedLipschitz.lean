/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.DissipativeSystem
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# One-sided Lipschitz bounds for ODE vector fields

A one-sided Lipschitz bound controls the component of a field difference along the state
separation. Its coefficient may vary with time and may be negative. Subtracting the scalar
field with that coefficient turns the bound into dissipativity.

## References

* Endre Süli, *Numerical Solution of Ordinary Differential Equations*, Mathematical Institute,
  University of Oxford, 2 March 2022, §5, Definition 16, inequality (94), p. 60.
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open scoped InnerProductSpace NNReal

variable {m : ℕ} {x₀ : ℝ} {ν : ℝ → ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}

/-- The field `f` has the prescribed one-sided Lipschitz bound `ν` on the closed time
half-line from `x₀` when subtracting `ν x` times the state gives a dissipative field. -/
def OneSidedLipschitzWith (ν : ℝ → ℝ) (x₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsDissipativeSystem x₀ (fun x u ↦ f x u - ν x • u)

/-- **One-sided Lipschitz condition.** There is a real-valued function `ν` of time such that
$\langle f(x,u)-f(x,v),u-v\rangle \le \nu(x)\|u-v\|^2$ for all $x\ge x_0$ and all states
$u,v$ in real Euclidean space. No sign, regularity, or boundedness assumption is made on `ν`,
and neither the field nor the bound is constrained before `x₀`. -/
def IsOneSidedLipschitz (x₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ ν, OneSidedLipschitzWith ν x₀ f

/-- For a field $f$, a time-dependent coefficient $\nu$ and an initial time $x_0$, the shifted-field
formulation `OneSidedLipschitzWith`, namely
$\langle (f(x,u)-\nu(x)u)-(f(x,v)-\nu(x)v), u-v\rangle \le 0$ for all $x \ge x_0$ and all $u$, $v$,
holds if and only if $\langle f(x,u)-f(x,v), u-v\rangle \le \nu(x)\|u-v\|^2$ for all $x \ge x_0$ and
all $u$, $v$. -/
theorem oneSidedLipschitzWith_iff : OneSidedLipschitzWith ν x₀ f ↔
    ∀ x ≥ x₀, ∀ u v, ⟪f x u - f x v, u - v⟫_ℝ ≤ ν x * ‖u - v‖ ^ 2 := by
  have h (x : ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
      ⟪(f x u - ν x • u) - (f x v - ν x • v), u - v⟫_ℝ =
        ⟪f x u - f x v, u - v⟫_ℝ - ν x * ‖u - v‖ ^ 2 := by
    rw [sub_sub_sub_comm, ← smul_sub, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  simp only [OneSidedLipschitzWith, IsDissipativeSystem, h, sub_nonpos]

/-- A witness nonpositive at every admissible time makes the original field dissipative. -/
theorem OneSidedLipschitzWith.isDissipativeSystem (hf : OneSidedLipschitzWith ν x₀ f)
    (hν : ∀ x ≥ x₀, ν x ≤ 0) : IsDissipativeSystem x₀ f := by
  intro x hx u v
  exact (oneSidedLipschitzWith_iff.mp hf x hx u v).trans
    (mul_nonpos_of_nonpos_of_nonneg (hν x hx) (sq_nonneg _))

/-- A zero one-sided Lipschitz bound is exactly dissipativity. -/
@[simp] theorem oneSidedLipschitzWith_zero_iff :
    OneSidedLipschitzWith (fun _ ↦ 0) x₀ f ↔ IsDissipativeSystem x₀ f := by
  simp only [oneSidedLipschitzWith_iff, zero_mul, IsDissipativeSystem]

/-- A spatial Lipschitz bound implies the same one-sided bound at each time. In particular,
a uniform ordinary Lipschitz constant gives a constant witness. -/
theorem oneSidedLipschitzWith_of_lipschitzWith {L : ℝ → ℝ≥0}
    (hf : ∀ x ≥ x₀, LipschitzWith (L x) (f x)) :
    OneSidedLipschitzWith (fun x ↦ (L x : ℝ)) x₀ f := by
  apply oneSidedLipschitzWith_iff.mpr
  intro x hx u v
  have hd := (hf x hx).dist_le_mul u v
  rw [dist_eq_norm, dist_eq_norm] at hd
  calc
    ⟪f x u - f x v, u - v⟫_ℝ ≤ ‖f x u - f x v‖ * ‖u - v‖ := real_inner_le_norm _ _
    _ ≤ (L x : ℝ) * ‖u - v‖ * ‖u - v‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = (L x : ℝ) * ‖u - v‖ ^ 2 := by rw [pow_two, mul_assoc]

/-- For a scalar dilation on a positive-dimensional space, the scalar itself is the least
one-sided coefficient at each admissible time, even when it is negative. -/
theorem oneSidedLipschitzWith_smul_iff (hm : 0 < m) (a : ℝ → ℝ) :
    OneSidedLipschitzWith ν x₀ (fun x (u : EuclideanSpace ℝ (Fin m)) ↦ a x • u) ↔
      ∀ x ≥ x₀, a x ≤ ν x := by
  rw [oneSidedLipschitzWith_iff]
  simp only [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor
  · intro h x hx
    let i : Fin m := ⟨0, hm⟩
    let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e]
    simpa [he] using h x hx e 0
  · intro h x hx u v
    exact mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

end MathlibExt.Analysis.Numerical
