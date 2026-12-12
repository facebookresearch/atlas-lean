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

/-- **Prescribed one-sided Lipschitz bound.** A function $\nu : \mathbb R \to \mathbb R$ is a
one-sided bound for a field $f$ on $\mathbb R^m$ from time $x_0$ if the shifted field
$(x,u) \mapsto f(x,u)-\nu(x)u$ is dissipative: for every $x \ge x_0$ and all $u,v \in \mathbb R^m$,
$\langle(f(x,u)-\nu(x)u)-(f(x,v)-\nu(x)v),u-v\rangle \le 0$.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2 March 2022),
§5, Definition 16, inequality (94), p. 60, for the bound with coefficient $\nu$;
the shifted-field formulation is derived here. -/
def OneSidedLipschitzWith (ν : ℝ → ℝ) (x₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsDissipativeSystem x₀ (fun x u ↦ f x u - ν x • u)

/-- **One-sided Lipschitz condition.** A field $f$ on $\mathbb R^m$ is one-sided Lipschitz
on $[x_0,\infty)$ if there exists a function $\nu : \mathbb R \to \mathbb R$ such that for
every $x \ge x_0$ and all $u,v \in \mathbb R^m$,
$\langle f(x,u)-f(x,v),u-v\rangle \le \nu(x)\|u-v\|^2$.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2 March 2022),
§5, Definition 16, inequality (94), p. 60. -/
def IsOneSidedLipschitz (x₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ ν, OneSidedLipschitzWith ν x₀ f

/-- **Shifted-field characterization.** For a field $f$ on $\mathbb R^m$, a coefficient
$\nu : \mathbb R \to \mathbb R$, and an initial time $x_0$, the shifted-field bound
$\langle(f(x,u)-\nu(x)u)-(f(x,v)-\nu(x)v),u-v\rangle \le 0$ holds for every $x \ge x_0$
and all $u,v \in \mathbb R^m$ if and only if
$\langle f(x,u)-f(x,v),u-v\rangle \le \nu(x)\|u-v\|^2$ holds for every $x \ge x_0$
and all $u,v \in \mathbb R^m$.

Source: derived here. -/
theorem oneSidedLipschitzWith_iff : OneSidedLipschitzWith ν x₀ f ↔
    ∀ x ≥ x₀, ∀ u v, ⟪f x u - f x v, u - v⟫_ℝ ≤ ν x * ‖u - v‖ ^ 2 := by
  have h (x : ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
      ⟪(f x u - ν x • u) - (f x v - ν x • v), u - v⟫_ℝ =
        ⟪f x u - f x v, u - v⟫_ℝ - ν x * ‖u - v‖ ^ 2 := by
    rw [sub_sub_sub_comm, ← smul_sub, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  simp only [OneSidedLipschitzWith, IsDissipativeSystem, h, sub_nonpos]

/-- **A nonpositive one-sided bound implies dissipativity.** Suppose $\nu(x) \le 0$ for every
$x \ge x_0$ and $\langle f(x,u)-f(x,v),u-v\rangle \le \nu(x)\|u-v\|^2$ for every $x \ge x_0$
and all $u,v \in \mathbb R^m$. Then $f$ is dissipative on $[x_0,\infty)$:
$\langle f(x,u)-f(x,v),u-v\rangle \le 0$ for every $x \ge x_0$ and all $u,v \in \mathbb R^m$.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations* (2 March 2022),
§5, remark following Definition 16, p. 60. -/
theorem OneSidedLipschitzWith.isDissipativeSystem (hf : OneSidedLipschitzWith ν x₀ f)
    (hν : ∀ x ≥ x₀, ν x ≤ 0) : IsDissipativeSystem x₀ f := by
  intro x hx u v
  exact (oneSidedLipschitzWith_iff.mp hf x hx u v).trans
    (mul_nonpos_of_nonpos_of_nonneg (hν x hx) (sq_nonneg _))

/-- **Zero one-sided bound and dissipativity.** The constant function $x \mapsto 0$ is a
one-sided Lipschitz bound for $f$ on $[x_0,\infty)$ if and only if $f$ is dissipative there:
$\langle f(x,u)-f(x,v),u-v\rangle \le 0$ for every $x \ge x_0$ and all $u,v \in \mathbb R^m$.

Source: derived here. -/
@[simp] theorem oneSidedLipschitzWith_zero_iff :
    OneSidedLipschitzWith (fun _ ↦ 0) x₀ f ↔ IsDissipativeSystem x₀ f := by
  simp only [oneSidedLipschitzWith_iff, zero_mul, IsDissipativeSystem]

/-- **A spatial Lipschitz estimate gives a one-sided bound.** Let $L : \mathbb R \to [0,\infty)$.
If $\|f(x,u)-f(x,v)\| \le L(x)\|u-v\|$ for every $x \ge x_0$ and all $u,v \in \mathbb R^m$,
then $\langle f(x,u)-f(x,v),u-v\rangle \le L(x)\|u-v\|^2$ for every $x \ge x_0$ and all
$u,v \in \mathbb R^m$.

Source: derived here from the Cauchy–Schwarz inequality. -/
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

/-- **One-sided bounds for a scalar dilation.** Let $m>0$ and $a,\nu : \mathbb R \to \mathbb R$.
For the field $(x,u) \mapsto a(x)u$ on $\mathbb R^m$, the inequality
$\langle a(x)u-a(x)v,u-v\rangle \le \nu(x)\|u-v\|^2$ holds for every $x \ge x_0$ and all
$u,v \in \mathbb R^m$ if and only if $a(x) \le \nu(x)$ for every $x \ge x_0$.

Source: derived here. -/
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
