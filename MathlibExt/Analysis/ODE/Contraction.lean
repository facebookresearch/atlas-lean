/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contracting systems and the matrix measure

A system `ẋ = f(x, t)` on a real normed space `E` is contracting when any two of its solutions
converge to each other exponentially. The matrix measure (logarithmic norm) of a continuous linear
operator `A` on `E`, for the operator norm induced by the norm of `E`, is
`μ(A) = lim_{h ↓ 0} (‖1 + h A‖ - 1) / h`. A negative bound `μ(Θ J Θ⁻¹) ≤ -c` on the generalized
Jacobian of the field, for a fixed continuous linear automorphism `Θ` of `E`, makes the system
contracting.

## Main definitions

* `matrixMeasure A`: the matrix measure of `A`, defined as the infimum over `h > 0` of
  `(‖1 + h A‖ - 1) / h`.
* `IsContractingSystemWith f c K`: any two solutions of `ẋ = f(x, t)` on `[0, ∞)` satisfy
  `‖x(t) - y(t)‖ ≤ K e^{-c t} ‖x(0) - y(0)‖`; `IsContractingSystem f`: this holds for some
  `c > 0` and some `K`.

## Main results

* `tendsto_matrixMeasure`: on a nonzero space, `(‖1 + h A‖ - 1) / h → matrixMeasure A` as
  `h ↓ 0`.
* `norm_sub_le_of_matrixMeasure_le`: on a convex set `s`, if `μ(Θ J(x, t) Θ⁻¹) ≤ -c` for all
  `x ∈ s` and `t ≥ t₀`, then any two solutions on `[t₀, ∞)` staying in `s` satisfy
  `‖Θ (x(t) - y(t))‖ ≤ e^{-c (t - t₀)} ‖Θ (x(t₀) - y(t₀))‖`.
* `isContractingSystem_of_matrixMeasure_le`: if `μ(Θ J(x, t) Θ⁻¹) ≤ -c < 0` for all `x` and `t ≥ 0`,
  the system is contracting.

## Implementation notes

* The quotients `(‖1 + h A‖ - 1) / h` do not decrease in `h`, since `1 + h₁ A` is a convex
  combination of `1` and `1 + h₂ A` for `0 < h₁ ≤ h₂`, and they are at least `-‖A‖` on a nonzero
  space. So their infimum over `h > 0` is their limit as `h ↓ 0`, which is how the source defines
  the matrix measure (`tendsto_matrixMeasure`). On the zero space every quotient is `-1 / h`, the
  infimum of the reals is the junk value `0`, and every solution is constant anyway.
* A solution on `[t₀, ∞)` is a curve with derivative `f(x(t), t)` within `[t₀, ∞)` at every
  `t ≥ t₀` (`IsSolutionFrom`). The field needs no regularity in `t`: at each time, only the
  field at that time is used.
* Proof of `norm_sub_le_of_matrixMeasure_le`. Fix a time `t` and write `w = Θ (x(t) - y(t))` and
  `w' = Θ (f(x(t), t) - f(y(t), t))`. The right derivative of `‖Θ (x - y)‖` at `t` is the one-sided
  derivative `N_w(w') = lim_{h ↓ 0} (‖w + h w'‖ - ‖w‖) / h` of the norm at `w`, a sublinear function
  of the direction with `N_w(A w) ≤ μ(A) ‖w‖` for every operator `A`. By Hahn–Banach
  (`exists_extension_of_le_sublinear`) some linear functional `ℓ ≤ N_w` has `ℓ(w') = N_w(w')`, and
  the scalar mean value theorem for `r ↦ ℓ(Θ f(y(t) + r (x(t) - y(t)), t))` gives a point `z` of
  the segment with `N_w(w') = ℓ(Θ J(z, t) Θ⁻¹ w) ≤ μ(Θ J(z, t) Θ⁻¹) ‖w‖ ≤ -c ‖w‖`. So the right
  Dini derivative of `‖Θ (x - y)‖` is at most `-c ‖Θ (x - y)‖`, and Mathlib's Grönwall inequality
  (`le_gronwallBound_of_liminf_deriv_right_le`) gives the exponential bound. The field only needs
  to be differentiable in `x` on the convex set; no continuity of the Jacobian is used.

## References

* G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys. Rev. E 82
  (2010), 041919; numbering of arXiv:1003.5704v2 (the version read): §2.1, Theorem 1 (contracting
  systems and the generalized Jacobian) and Table 1 (the matrix measures of the norms `|·|₁`,
  `|·|₂` and `|·|∞`).
* G. Russo, M. di Bernardo and E. D. Sontag, "Global entrainment of transcriptional systems to
  periodic inputs", PLoS Comput. Biol. 6(4) (2010), e1000739: Introduction, "Mathematical tools"
  (the matrix measure as a limit, and Theorem 1, global contraction on a convex set).
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Analysis.ODE.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The matrix measure -/

/-- **Matrix measure.** The matrix measure (logarithmic norm) of a continuous linear operator $A$
on a real normed space $E$, for the operator norm induced by the norm of $E$: the infimum over
$h > 0$ of $(\|1 + hA\| - 1)/h$. On the zero space, where these quotients are unbounded below,
it is read as $0$.

Source: introduced here, for the matrix measure of G. Russo, M. di Bernardo and E. D. Sontag,
"Global entrainment of transcriptional systems to periodic inputs", PLoS Comput. Biol. 6(4)
(2010), e1000739, Introduction, "Mathematical tools", which is stated there as the limit of
$(\|I + hA\| - 1)/h$ as $h \downarrow 0$, for real square matrices and the matrix norm induced by
a vector norm on $\mathbb{R}^n$. -/
noncomputable def matrixMeasure (A : E →L[ℝ] E) : ℝ :=
  ⨅ h : Ioi (0 : ℝ), (‖1 + (h : ℝ) • A‖ - 1) / h

/-- The difference quotients of the operator norm that define the matrix measure do not decrease
in `h`. -/
private theorem quotient_mono (A : E →L[ℝ] E) {h₁ h₂ : ℝ} (h₁0 : 0 < h₁) (h₁₂ : h₁ ≤ h₂) :
    (‖1 + h₁ • A‖ - 1) / h₁ ≤ (‖1 + h₂ • A‖ - 1) / h₂ := by
  have h₂0 : 0 < h₂ := lt_of_lt_of_le h₁0 h₁₂
  set θ := h₁ / h₂ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ h₁₂ h₂0.le
  have hθh : θ * h₂ = h₁ := by rw [hθ]; field_simp
  have hdecomp : (1 : E →L[ℝ] E) + h₁ • A = (1 - θ) • (1 : E →L[ℝ] E) + θ • (1 + h₂ • A) := by
    rw [smul_add, smul_smul, hθh, sub_smul, one_smul]
    abel
  have hnorm : ‖(1 : E →L[ℝ] E) + h₁ • A‖ ≤ (1 - θ) + θ * ‖1 + h₂ • A‖ := by
    rw [hdecomp]
    calc ‖(1 - θ) • (1 : E →L[ℝ] E) + θ • (1 + h₂ • A)‖
        ≤ ‖(1 - θ) • (1 : E →L[ℝ] E)‖ + ‖θ • (1 + h₂ • A)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖(1 : E →L[ℝ] E)‖ + θ * ‖1 + h₂ • A‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * 1 + θ * ‖1 + h₂ • A‖ := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = (1 - θ) + θ * ‖1 + h₂ • A‖ := by ring
  rw [div_le_div_iff₀ h₁0 h₂0]
  have : (‖(1 : E →L[ℝ] E) + h₁ • A‖ - 1) ≤ θ * (‖1 + h₂ • A‖ - 1) := by linarith
  calc (‖(1 : E →L[ℝ] E) + h₁ • A‖ - 1) * h₂ ≤ θ * (‖1 + h₂ • A‖ - 1) * h₂ :=
        mul_le_mul_of_nonneg_right this h₂0.le
    _ = (‖1 + h₂ • A‖ - 1) * h₁ := by rw [← hθh]; ring

private theorem neg_norm_le_quotient [Nontrivial E] (A : E →L[ℝ] E) {h : ℝ} (hh : 0 < h) :
    -‖A‖ ≤ (‖1 + h • A‖ - 1) / h := by
  rw [le_div_iff₀ hh]
  have h1 : ‖(1 : E →L[ℝ] E)‖ = 1 := norm_one
  have h2 : ‖(1 : E →L[ℝ] E)‖ - ‖h • A‖ ≤ ‖1 + h • A‖ := by
    have := norm_add_le ((1 : E →L[ℝ] E) + h • A) (-(h • A))
    have h3 : (1 : E →L[ℝ] E) + h • A + -(h • A) = 1 := by abel
    rw [h3, norm_neg] at this
    linarith
  rw [norm_smul, Real.norm_of_nonneg hh.le, h1] at h2
  nlinarith

private theorem bddBelow_quotient [Nontrivial E] (A : E →L[ℝ] E) :
    BddBelow (range fun h : Ioi (0 : ℝ) => (‖1 + (h : ℝ) • A‖ - 1) / h) :=
  ⟨-‖A‖, by
    rintro _ ⟨h, rfl⟩
    exact neg_norm_le_quotient A h.2⟩

-- On a nonzero space, every quotient bounds the matrix measure above.
theorem matrixMeasure_le_quotient [Nontrivial E] (A : E →L[ℝ] E) {h : ℝ} (hh : 0 < h) :
    matrixMeasure A ≤ (‖1 + h • A‖ - 1) / h :=
  ciInf_le (bddBelow_quotient A) (⟨h, hh⟩ : Ioi (0 : ℝ))

-- The matrix measure of `A` is at least `-‖A‖`.
theorem neg_norm_le_matrixMeasure [Nontrivial E] (A : E →L[ℝ] E) : -‖A‖ ≤ matrixMeasure A :=
  le_ciInf fun h => neg_norm_le_quotient A h.2

-- A bound above the matrix measure is above some quotient.
theorem exists_quotient_lt_of_matrixMeasure_lt {A : E →L[ℝ] E} {r : ℝ}
    (hr : matrixMeasure A < r) : ∃ h > 0, (‖1 + h • A‖ - 1) / h < r := by
  obtain ⟨⟨h, hh⟩, hlt⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨h, hh, hlt⟩

/-- **Matrix measure as a limit.** On a nonzero real normed space, the matrix measure of a
continuous linear operator $A$ is the limit of $(\|1 + hA\| - 1)/h$ as $h$ tends to $0$ from
above.

Source: G. Russo, M. di Bernardo and E. D. Sontag, "Global entrainment of transcriptional systems
to periodic inputs", PLoS Comput. Biol. 6(4) (2010), e1000739, Introduction, "Mathematical tools",
which states that the limit exists, for real square matrices. -/
theorem tendsto_matrixMeasure [Nontrivial E] (A : E →L[ℝ] E) :
    Tendsto (fun h : ℝ => (‖1 + h • A‖ - 1) / h) (𝓝[>] 0) (𝓝 (matrixMeasure A)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact lt_of_lt_of_le ha (matrixMeasure_le_quotient A hh)
  · obtain ⟨h₁, hh₁, hlt⟩ := exists_quotient_lt_of_matrixMeasure_lt hb
    filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
    exact lt_of_le_of_lt (quotient_mono A hh.1 hh.2.le) hlt

private theorem norm_one_add_smul_smul_one [Nontrivial E] (a h : ℝ) :
    ‖(1 : E →L[ℝ] E) + h • a • (1 : E →L[ℝ] E)‖ = |1 + h * a| := by
  have : (1 : E →L[ℝ] E) + h • a • (1 : E →L[ℝ] E) = (1 + h * a) • (1 : E →L[ℝ] E) := by
    rw [smul_smul, add_smul, one_smul]
  rw [this, norm_smul, norm_one, mul_one, Real.norm_eq_abs]

-- On a nonzero space, the matrix measure of `a • 1` is `a`.
theorem matrixMeasure_smul_one [Nontrivial E] (a : ℝ) :
    matrixMeasure (a • (1 : E →L[ℝ] E)) = a := by
  refine le_antisymm ?_ (le_ciInf fun h => ?_)
  · -- for small `h`, the quotient is `a`
    obtain ⟨h, hh, hsmall⟩ : ∃ h : ℝ, 0 < h ∧ 0 ≤ 1 + h * a := by
      refine ⟨1 / (|a| + 1), by positivity, ?_⟩
      have h1 : 0 < |a| + 1 := by positivity
      have h2 : |1 / (|a| + 1) * a| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (|a| + 1)), div_mul_eq_mul_div,
          one_mul, div_lt_one h1]
        linarith
      linarith [neg_abs_le (1 / (|a| + 1) * a)]
    calc matrixMeasure (a • (1 : E →L[ℝ] E))
        ≤ (‖1 + h • a • (1 : E →L[ℝ] E)‖ - 1) / h := matrixMeasure_le_quotient _ hh
      _ = a := by
          rw [norm_one_add_smul_smul_one, abs_of_nonneg hsmall]
          field_simp
          ring
  · have hh : (0 : ℝ) < h := h.2
    rw [norm_one_add_smul_smul_one, le_div_iff₀ hh]
    linarith [le_abs_self (1 + (h : ℝ) * a)]

/-! ### Contracting systems -/

-- A solution of `ẋ = f(x, t)` on `[t₀, ∞)`: a curve with derivative `f(x(t), t)` within `[t₀, ∞)`
-- at every `t ≥ t₀`, so a two-sided derivative after `t₀` and a right derivative at `t₀`.
def IsSolutionFrom (f : E → ℝ → E) (t₀ : ℝ) (x : ℝ → E) : Prop :=
  ∀ t, t₀ ≤ t → HasDerivWithinAt x (f (x t) t) (Ici t₀) t

/-- **Contracting system with a given rate.** The system $\dot x = f(x, t)$ on a real normed space
$E$ is contracting with rate $c$ and gain $K$ if any two of its solutions $x$, $y$ on
$[0, \infty)$ satisfy $\|x(t) - y(t)\| \le K e^{-ct} \|x(0) - y(0)\|$ for every $t \ge 0$. A
solution on $[0, \infty)$ is a curve with derivative $f(x(t), t)$ at every $t > 0$ and right
derivative $f(x(0), 0)$ at $0$.

Source: introduced here, for the contracting systems of G. Russo and J.-J. E. Slotine, "Global
convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of
arXiv:1003.5704v2 (the version read), §2.1, Theorem 1, which are stated there as the smooth
systems on $\mathbb{R}^m$ whose trajectories converge exponentially to each other, at the rate
$\lambda$. -/
def IsContractingSystemWith (f : E → ℝ → E) (c K : ℝ) : Prop :=
  ∀ x y : ℝ → E, IsSolutionFrom f 0 x → IsSolutionFrom f 0 y → ∀ t, 0 ≤ t →
    ‖x t - y t‖ ≤ K * Real.exp (-(c * t)) * ‖x 0 - y 0‖

/-- **Contracting system.** The system $\dot x = f(x, t)$ on a real normed space $E$ is
contracting if it is contracting with some rate $c > 0$ and some gain $K$
(`IsContractingSystemWith`): any two of its solutions on $[0, \infty)$ converge to each other
exponentially.

Source: introduced here, for the contracting systems of G. Russo and J.-J. E. Slotine, "Global
convergence of quorum-sensing networks", Phys. Rev. E 82 (2010), 041919; numbering of
arXiv:1003.5704v2 (the version read), §2.1, Theorem 1, which are stated there as the smooth
systems on $\mathbb{R}^m$ whose trajectories converge exponentially to each other. -/
def IsContractingSystem (f : E → ℝ → E) : Prop :=
  ∃ c > 0, ∃ K, IsContractingSystemWith f c K

/-! ### The one-sided derivative of the norm -/

-- The quotients `(‖w + h v‖ - ‖w‖) / h` defining the derivative of the norm at `w` in the
-- direction `v` do not decrease in `h`.
private theorem dirQuot_mono (w v : E) {h₁ h₂ : ℝ} (h₁0 : 0 < h₁) (h₁₂ : h₁ ≤ h₂) :
    (‖w + h₁ • v‖ - ‖w‖) / h₁ ≤ (‖w + h₂ • v‖ - ‖w‖) / h₂ := by
  have h₂0 : 0 < h₂ := lt_of_lt_of_le h₁0 h₁₂
  set θ := h₁ / h₂ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := div_le_one_of_le₀ h₁₂ h₂0.le
  have hθh : θ * h₂ = h₁ := by rw [hθ]; field_simp
  have hdecomp : w + h₁ • v = (1 - θ) • w + θ • (w + h₂ • v) := by
    rw [smul_add, smul_smul, hθh, sub_smul, one_smul]
    abel
  have hnorm : ‖w + h₁ • v‖ ≤ (1 - θ) * ‖w‖ + θ * ‖w + h₂ • v‖ := by
    rw [hdecomp]
    calc ‖(1 - θ) • w + θ • (w + h₂ • v)‖ ≤ ‖(1 - θ) • w‖ + ‖θ • (w + h₂ • v)‖ :=
          norm_add_le _ _
      _ = (1 - θ) * ‖w‖ + θ * ‖w + h₂ • v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
  rw [div_le_div_iff₀ h₁0 h₂0]
  have : ‖w + h₁ • v‖ - ‖w‖ ≤ θ * (‖w + h₂ • v‖ - ‖w‖) := by linarith
  calc (‖w + h₁ • v‖ - ‖w‖) * h₂ ≤ θ * (‖w + h₂ • v‖ - ‖w‖) * h₂ :=
        mul_le_mul_of_nonneg_right this h₂0.le
    _ = (‖w + h₂ • v‖ - ‖w‖) * h₁ := by rw [← hθh]; ring

private theorem dirQuot_bounds (w v : E) {h : ℝ} (hh : 0 < h) :
    -‖v‖ ≤ (‖w + h • v‖ - ‖w‖) / h ∧ (‖w + h • v‖ - ‖w‖) / h ≤ ‖v‖ := by
  have h1 : ‖w + h • v‖ ≤ ‖w‖ + h * ‖v‖ := by
    have := norm_add_le w (h • v)
    rwa [norm_smul, Real.norm_of_nonneg hh.le] at this
  have h2 : ‖w‖ ≤ ‖w + h • v‖ + h * ‖v‖ := by
    have := norm_add_le (w + h • v) (-(h • v))
    rwa [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_of_nonneg hh.le] at this
  constructor
  · rw [le_div_iff₀ hh]; linarith
  · rw [div_le_iff₀ hh]; linarith

-- The one-sided derivative of the norm at `w` in the direction `v`.
private noncomputable def normDeriv (w v : E) : ℝ :=
  ⨅ h : Ioi (0 : ℝ), (‖w + (h : ℝ) • v‖ - ‖w‖) / h

private theorem bddBelow_dirQuot (w v : E) :
    BddBelow (range fun h : Ioi (0 : ℝ) => (‖w + (h : ℝ) • v‖ - ‖w‖) / h) :=
  ⟨-‖v‖, by
    rintro _ ⟨h, rfl⟩
    exact (dirQuot_bounds w v h.2).1⟩

private theorem normDeriv_le_dirQuot (w v : E) {h : ℝ} (hh : 0 < h) :
    normDeriv w v ≤ (‖w + h • v‖ - ‖w‖) / h :=
  ciInf_le (bddBelow_dirQuot w v) (⟨h, hh⟩ : Ioi (0 : ℝ))

private theorem tendsto_dirQuot (w v : E) :
    Tendsto (fun h : ℝ => (‖w + h • v‖ - ‖w‖) / h) (𝓝[>] 0) (𝓝 (normDeriv w v)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact lt_of_lt_of_le ha (normDeriv_le_dirQuot w v hh)
  · obtain ⟨⟨h₁, hh₁⟩, hlt⟩ := exists_lt_of_ciInf_lt hb
    filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
    exact lt_of_le_of_lt (dirQuot_mono w v hh.1 hh.2.le) hlt

private theorem normDeriv_zero (w : E) : normDeriv w 0 = 0 := by
  simp [normDeriv]

private theorem normDeriv_smul (w v : E) {a : ℝ} (ha : 0 < a) :
    normDeriv w (a • v) = a * normDeriv w v := by
  have hq : ∀ h : ℝ, 0 < h →
      (‖w + h • a • v‖ - ‖w‖) / h = a * ((‖w + (h * a) • v‖ - ‖w‖) / (h * a)) := by
    intro h hh
    rw [smul_smul]
    field_simp
  have hlim : Tendsto (fun h : ℝ => (‖w + h • a • v‖ - ‖w‖) / h) (𝓝[>] 0)
      (𝓝 (a * normDeriv w v)) := by
    have hcomp : Tendsto (fun h : ℝ => h * a) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun h : ℝ => h * a) (𝓝 0) (𝓝 (0 * a)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact mul_pos hh ha
    refine ((tendsto_dirQuot w v).comp hcomp).const_mul a |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (hq h hh).symm
  exact tendsto_nhds_unique (tendsto_dirQuot w (a • v)) hlim

private theorem normDeriv_add_le (w u v : E) :
    normDeriv w (u + v) ≤ normDeriv w u + normDeriv w v := by
  have hle : ∀ h : ℝ, 0 < h → normDeriv w (u + v) ≤
      (‖w + (2 * h) • u‖ - ‖w‖) / (2 * h) + (‖w + (2 * h) • v‖ - ‖w‖) / (2 * h) := by
    intro h hh
    refine (normDeriv_le_dirQuot w (u + v) hh).trans ?_
    have hmid : w + h • (u + v) =
        (1 / 2 : ℝ) • (w + (2 * h) • u) + (1 / 2 : ℝ) • (w + (2 * h) • v) := by
      module
    have hn : ‖w + h • (u + v)‖ ≤ (1 / 2) * ‖w + (2 * h) • u‖ + (1 / 2) * ‖w + (2 * h) • v‖ := by
      rw [hmid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [← add_div, div_le_div_iff₀ hh (by positivity)]
    nlinarith
  have hcomp : Tendsto (fun h : ℝ => 2 * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun h : ℝ => 2 * h) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact mem_Ioi.2 (by positivity)
  have hlim := ((tendsto_dirQuot w u).comp hcomp).add ((tendsto_dirQuot w v).comp hcomp)
  exact ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact hle h hh)

private theorem normDeriv_le_norm (w v : E) : normDeriv w v ≤ ‖v‖ :=
  (normDeriv_le_dirQuot w v one_pos).trans (dirQuot_bounds w v one_pos).2

private theorem normDeriv_apply_le (A : E →L[ℝ] E) (w : E) :
    normDeriv w (A w) ≤ matrixMeasure A * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [normDeriv_zero]
  have : Nontrivial E := ⟨⟨w, 0, hw⟩⟩
  have hle : ∀ h : ℝ, 0 < h → normDeriv w (A w) ≤ (‖1 + h • A‖ - 1) / h * ‖w‖ := by
    intro h hh
    refine (normDeriv_le_dirQuot w (A w) hh).trans ?_
    have : ‖w + h • A w‖ ≤ ‖1 + h • A‖ * ‖w‖ := by
      have h1 : w + h • A w = (1 + h • A) w := by simp
      rw [h1]
      exact (1 + h • A).le_opNorm w
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hh]
    nlinarith [norm_nonneg w]
  exact ge_of_tendsto ((tendsto_matrixMeasure A).mul_const ‖w‖) (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact hle h hh)

-- The maximum formula for the one-sided derivative of the norm, through Hahn–Banach: a linear
-- functional below `normDeriv w` that agrees with it at `v₀`.
private theorem exists_linear_le_normDeriv (w v₀ : E) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ v₀ = normDeriv w v₀ ∧ ∀ v, ℓ v ≤ normDeriv w v := by
  have H : ∀ c : ℝ, c • v₀ = 0 → (RingHom.id ℝ) c • normDeriv w v₀ = 0 := by
    intro c hc
    rcases smul_eq_zero.1 hc with h | h
    · simp [h]
    · simp [h, normDeriv_zero]
  obtain ⟨g, hg, hgN⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton' v₀ (normDeriv w v₀) H) (normDeriv w)
    (fun c hc v => normDeriv_smul w v hc) (normDeriv_add_le w) (by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hval := LinearPMap.mkSpanSingleton'_apply v₀ (normDeriv w v₀) H c hx
      rw [RingHom.id_apply, smul_eq_mul] at hval
      change LinearPMap.mkSpanSingleton' v₀ (normDeriv w v₀) H ⟨c • v₀, hx⟩ ≤
        normDeriv w (c • v₀)
      rw [hval]
      rcases lt_trichotomy c 0 with hc | rfl | hc
      · have h1 := normDeriv_add_le w v₀ (-v₀)
        rw [add_neg_cancel, normDeriv_zero] at h1
        have h2 : c • v₀ = (-c) • (-v₀) := by rw [neg_smul_neg]
        rw [h2, normDeriv_smul w (-v₀) (by linarith)]
        nlinarith
      · simp [normDeriv_zero]
      · rw [normDeriv_smul w v₀ hc])
  refine ⟨g, ?_, hgN⟩
  have hv : v₀ ∈ (LinearPMap.mkSpanSingleton' v₀ (normDeriv w v₀) H).domain :=
    Submodule.mem_span_singleton_self v₀
  have := hg ⟨v₀, hv⟩
  rw [LinearPMap.mkSpanSingleton'_apply_self] at this
  exact this

/-! ### Contraction from a negative matrix measure -/

-- The step estimate: along a segment where the generalized Jacobian has matrix measure at most
-- `-c`, the derivative of the norm of the `Θ`-difference in the direction of the field's
-- `Θ`-difference is at most `-c` times that norm.
private theorem normDeriv_le_of_matrixMeasure_le {f : E → E} {J : E → E →L[ℝ] E} {s : Set E}
    (hs : Convex ℝ s) (hJ : ∀ x ∈ s, HasFDerivAt f (J x) x) (Θ : E ≃L[ℝ] E) {c : ℝ}
    (hμ : ∀ x ∈ s, matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c)
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) :
    normDeriv (Θ (p - q)) (Θ (f p - f q)) ≤ -c * ‖Θ (p - q)‖ := by
  set w := Θ (p - q)
  obtain ⟨ℓ, hℓv, hℓN⟩ := exists_linear_le_normDeriv w (Θ (f p - f q))
  have hℓb : ∀ v, |ℓ v| ≤ 1 * ‖v‖ := by
    intro v
    rw [one_mul, abs_le]
    constructor
    · have := (hℓN (-v)).trans (normDeriv_le_norm w (-v))
      rw [map_neg, norm_neg] at this
      linarith
    · exact (hℓN v).trans (normDeriv_le_norm w v)
  set L : E →L[ℝ] ℝ := ℓ.mkContinuous 1 fun v => by rw [Real.norm_eq_abs]; exact hℓb v
  have hL : ∀ v, L v = ℓ v := fun v => rfl
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, q + r • (p - q) ∈ s := fun r hr => by
    have := hs.add_smul_sub_mem hq hp hr
    simpa using this
  set φ : ℝ → ℝ := fun r => L (Θ (f (q + r • (p - q))))
  have hφ : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (L (Θ (J (q + r • (p - q)) (p - q)))) r := by
    intro r hr
    have hline : HasDerivAt (fun r : ℝ => q + r • (p - q)) (p - q) r := by
      simpa using ((hasDerivAt_id r).smul_const (p - q)).const_add q
    have h1 := (hJ _ (hseg r hr)).comp_hasDerivAt r hline
    exact ((L.comp (Θ : E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt r h1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun r => L (Θ (J (q + r • (p - q)) (p - q)))) zero_lt_one
    (fun r hr => (hφ r hr).continuousAt.continuousWithinAt)
    (fun r hr => hφ r (Ioo_subset_Icc_self hr))
  have hφ01 : φ 1 - φ 0 = ℓ (Θ (f p - f q)) := by
    simp only [φ, hL, one_smul, add_sub_cancel, zero_smul, add_zero, map_sub]
  rw [sub_zero, div_one, hφ01, hℓv] at hslope
  set z := q + ξ • (p - q)
  have hA : Θ (J z (p - q)) =
      ((Θ : E →L[ℝ] E) ∘L J z ∘L (Θ.symm : E →L[ℝ] E)) w := by
    simp [w]
  rw [← hslope, hL, hA]
  calc ℓ (((Θ : E →L[ℝ] E) ∘L J z ∘L (Θ.symm : E →L[ℝ] E)) w)
      ≤ normDeriv w (((Θ : E →L[ℝ] E) ∘L J z ∘L (Θ.symm : E →L[ℝ] E)) w) := hℓN _
    _ ≤ matrixMeasure ((Θ : E →L[ℝ] E) ∘L J z ∘L (Θ.symm : E →L[ℝ] E)) * ‖w‖ :=
        normDeriv_apply_le _ w
    _ ≤ -c * ‖w‖ := mul_le_mul_of_nonneg_right (hμ z (hseg ξ (Ioo_subset_Icc_self hξ)))
        (norm_nonneg w)

/-- **Contraction from a negative matrix measure.** Let $s$ be a convex set in a real normed
space $E$, and let $\dot x = f(x, t)$ be a system whose field $f(\cdot, t)$ has, for every
$t \ge t_0$, a derivative $J(x, t)$ at every $x \in s$. If, for some continuous linear
automorphism $\Theta$ of $E$ and every $x \in s$ and $t \ge t_0$, the matrix measure of the
generalized Jacobian $\Theta J(x, t) \Theta^{-1}$ is at most $-c$, then any two solutions $x$,
$y$ on $[t_0, \infty)$ that stay in $s$ satisfy
$\|\Theta (x(t) - y(t))\| \le e^{-c (t - t_0)} \|\Theta (x(t_0) - y(t_0))\|$ for every
$t \ge t_0$.

Source's version: for $\Theta = I$, $t_0 = 0$, a convex set $s$ of $\mathbb{R}^n$ invariant for
the flow, a field continuous in $(t, x)$ and differentiable in $x$ with Jacobian continuous in
$(t, x)$, and the matrix measure of some vector norm, infinitesimal contraction with rate $c^2$
gives $|x(t) - y(t)| \le e^{-c^2 t} |x(0) - y(0)|$ for every $t \ge 0$.

Source: G. Russo, M. di Bernardo and E. D. Sontag, "Global entrainment of transcriptional systems
to periodic inputs", PLoS Comput. Biol. 6(4) (2010), e1000739, Introduction, "Mathematical tools",
Theorem 1; G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks",
Phys. Rev. E 82 (2010), 041919, numbering of arXiv:1003.5704v2 (the version read), §2.1,
Theorem 1 (the generalized Jacobian); the extension to real normed spaces, to any start time, to
a set that holds just the two solutions and to fields with only a derivative in $x$ is derived
here. -/
theorem norm_sub_le_of_matrixMeasure_le {f : E → ℝ → E} {J : E → ℝ → E →L[ℝ] E} {s : Set E}
    (hs : Convex ℝ s) {t₀ c : ℝ}
    (hJ : ∀ t, t₀ ≤ t → ∀ x ∈ s, HasFDerivAt (fun y => f y t) (J x t) x) (Θ : E ≃L[ℝ] E)
    (hμ : ∀ t, t₀ ≤ t → ∀ x ∈ s,
      matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x t ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c)
    {x y : ℝ → E} (hx : IsSolutionFrom f t₀ x) (hy : IsSolutionFrom f t₀ y)
    (hxs : ∀ t, t₀ ≤ t → x t ∈ s) (hys : ∀ t, t₀ ≤ t → y t ∈ s) (t : ℝ) (ht : t₀ ≤ t) :
    ‖Θ (x t - y t)‖ ≤ Real.exp (-(c * (t - t₀))) * ‖Θ (x t₀ - y t₀)‖ := by
  set D : ℝ → ℝ := fun τ => ‖Θ (x τ - y τ)‖ with hDdef
  have he : ∀ τ, t₀ ≤ τ → HasDerivWithinAt (fun τ => Θ (x τ - y τ))
      (Θ (f (x τ) τ - f (y τ) τ)) (Ici t₀) τ := fun τ hτ =>
    (Θ : E →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt τ ((hx τ hτ).sub (hy τ hτ))
  have hDc : ContinuousOn D (Icc t₀ t) := fun τ hτ =>
    ((he τ hτ.1).continuousWithinAt.norm).mono Icc_subset_Ici_self
  have hslope : ∀ τ ∈ Ico t₀ t, ∀ r, -c * D τ < r →
      ∃ᶠ z in 𝓝[>] τ, (z - τ)⁻¹ * (D z - D τ) < r := by
    intro τ hτ r hr
    set w := Θ (x τ - y τ)
    set w' := Θ (f (x τ) τ - f (y τ) τ)
    have hN : normDeriv w w' ≤ -c * D τ :=
      normDeriv_le_of_matrixMeasure_le hs (hJ τ hτ.1) Θ (hμ τ hτ.1) (hxs τ hτ.1) (hys τ hτ.1)
    set δ := (r - normDeriv w w') / 2 with hδdef
    have hδ : 0 < δ := by rw [hδdef]; linarith
    have hq : ∀ᶠ z in 𝓝[>] τ, (‖w + (z - τ) • w'‖ - ‖w‖) / (z - τ) < normDeriv w w' + δ := by
      have hshift : Tendsto (fun z => z - τ) (𝓝[>] τ) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have := ((continuous_sub_right τ).tendsto τ).mono_left (nhdsWithin_le_nhds (s := Ioi τ))
          simpa using this
        · filter_upwards [self_mem_nhdsWithin] with z (hz : τ < z)
          exact sub_pos.2 hz
      exact ((tendsto_dirQuot w w').comp hshift).eventually (gt_mem_nhds (by linarith))
    have hlo := hasDerivWithinAt_iff_isLittleO.1 ((he τ hτ.1).mono (Ioi_subset_Ici hτ.1))
    have hlo' := hlo.def hδ
    refine Eventually.frequently ?_
    filter_upwards [hlo', hq, self_mem_nhdsWithin] with z hz hqz (hzI : τ < z)
    have hzτ : 0 < z - τ := sub_pos.2 hzI
    have hDz : D z ≤ ‖w + (z - τ) • w'‖ + δ * (z - τ) := by
      have htri : D z ≤ ‖w + (z - τ) • w'‖ + ‖Θ (x z - y z) - w - (z - τ) • w'‖ := by
        have := norm_add_le (w + (z - τ) • w') (Θ (x z - y z) - w - (z - τ) • w')
        rw [hDdef]
        convert this using 2
        abel
      rw [Real.norm_of_nonneg hzτ.le] at hz
      linarith
    have hqz' := hqz
    rw [div_lt_iff₀ hzτ] at hqz'
    rw [inv_mul_lt_iff₀ hzτ]
    have hDτ : D τ = ‖w‖ := rfl
    have key : (normDeriv w w' + δ) * (z - τ) + δ * (z - τ) = (z - τ) * r := by
      rw [hδdef]; ring
    linarith
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := D) (f' := fun τ => -c * D τ)
    (δ := D t₀) (K := -c) (ε := 0) hDc hslope le_rfl (fun τ _ => by simp) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0] at hgr
  calc ‖Θ (x t - y t)‖ = D t := rfl
    _ ≤ D t₀ * Real.exp (-c * (t - t₀)) := hgr
    _ = Real.exp (-(c * (t - t₀))) * ‖Θ (x t₀ - y t₀)‖ := by
        rw [mul_comm, neg_mul]

-- Under the criterion, the system is contracting with rate `c` and gain `‖Θ⁻¹‖ ‖Θ‖`.
theorem isContractingSystemWith_of_matrixMeasure_le {f : E → ℝ → E} {J : E → ℝ → E →L[ℝ] E}
    (hJ : ∀ t, 0 ≤ t → ∀ x, HasFDerivAt (fun y => f y t) (J x t) x) (Θ : E ≃L[ℝ] E) {c : ℝ}
    (hμ : ∀ t, 0 ≤ t → ∀ x,
      matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x t ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c) :
    IsContractingSystemWith f c (‖(Θ.symm : E →L[ℝ] E)‖ * ‖(Θ : E →L[ℝ] E)‖) := by
  intro x y hx hy t ht
  have h := norm_sub_le_of_matrixMeasure_le convex_univ (fun τ hτ z _ => hJ τ hτ z)
    Θ (fun τ hτ z _ => hμ τ hτ z) hx hy
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) t ht
  rw [sub_zero] at h
  calc ‖x t - y t‖ = ‖(Θ.symm : E →L[ℝ] E) (Θ (x t - y t))‖ := by simp
    _ ≤ ‖(Θ.symm : E →L[ℝ] E)‖ * ‖Θ (x t - y t)‖ :=
        (Θ.symm : E →L[ℝ] E).le_opNorm (Θ (x t - y t))
    _ ≤ ‖(Θ.symm : E →L[ℝ] E)‖ * (Real.exp (-(c * t)) * ‖Θ (x 0 - y 0)‖) := by
        gcongr
    _ ≤ ‖(Θ.symm : E →L[ℝ] E)‖ * (Real.exp (-(c * t)) *
          (‖(Θ : E →L[ℝ] E)‖ * ‖x 0 - y 0‖)) := by
        gcongr
        exact (Θ : E →L[ℝ] E).le_opNorm (x 0 - y 0)
    _ = ‖(Θ.symm : E →L[ℝ] E)‖ * ‖(Θ : E →L[ℝ] E)‖ * Real.exp (-(c * t)) * ‖x 0 - y 0‖ := by
        ring

/-- **Contraction criterion.** Let $\dot x = f(x, t)$ be a system on a real normed space $E$
whose field $f(\cdot, t)$ has, for every $t \ge 0$, a derivative $J(x, t)$ at every $x$. If, for
some continuous linear automorphism $\Theta$ of $E$ and some $c > 0$, the matrix measure of the
generalized Jacobian $\Theta J(x, t) \Theta^{-1}$ is at most $-c$ for every $x$ and $t \ge 0$,
then the system is contracting.

Source's version: for a smooth field on $\mathbb{R}^m$ and the matrix measures of the norms
$|\cdot|_1$, $|\cdot|_2$ and $|\cdot|_\infty$.

Source: G. Russo and J.-J. E. Slotine, "Global convergence of quorum-sensing networks", Phys.
Rev. E 82 (2010), 041919, numbering of arXiv:1003.5704v2 (the version read), §2.1, Theorem 1 and
Table 1; the extension to real normed spaces and to fields with only a derivative in $x$ is
derived here. -/
theorem isContractingSystem_of_matrixMeasure_le {f : E → ℝ → E} {J : E → ℝ → E →L[ℝ] E}
    (hJ : ∀ t, 0 ≤ t → ∀ x, HasFDerivAt (fun y => f y t) (J x t) x) (Θ : E ≃L[ℝ] E) {c : ℝ}
    (hc : 0 < c)
    (hμ : ∀ t, 0 ≤ t → ∀ x,
      matrixMeasure ((Θ : E →L[ℝ] E) ∘L J x t ∘L (Θ.symm : E →L[ℝ] E)) ≤ -c) :
    IsContractingSystem f :=
  ⟨c, hc, _, isContractingSystemWith_of_matrixMeasure_le hJ Θ hμ⟩

end MathlibExt.Analysis.ODE.Contraction
