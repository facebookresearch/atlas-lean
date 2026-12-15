/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.IntegratedIntensityClock
public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Process.ReactionPathJ1
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology

/-! # Random time-change models for two reaction couplings -/

/-- A partition starts at zero, is strictly increasing, and covers the entire half-line. -/
def IsPartition (s : ℕ → ℝ≥0) : Prop :=
  s 0 = 0 ∧ StrictMono s ∧ Tendsto s atTop atTop

/-- The supremum of all partition interval lengths, allowing an infinite mesh. -/
noncomputable def partitionMesh (s : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ m, ((s (m + 1) - s m : ℝ≥0) : ℝ≥0∞)

/-- Finite integrated intensities on every bounded interval, almost surely: each integrated
intensity is a finite Lebesgue integral. Remark: for the Poisson time-change representation this
is non-explosion of the reaction counts. -/
def HasFiniteClocks {Ω : Type*} [MeasurableSpace Ω] (d R : ℕ) (P : Measure Ω)
    (rate : Fin R → (Fin d → ℝ) → ℝ≥0) (X : Ω → ReactionPath d) : Prop :=
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ k,
    IntegrableOn (fun v : ℝ => (rate k (X ω v.toNNReal) : ℝ)) (Icc 0 (T : ℝ))

/-- Independent unit-rate Poisson drivers as entire random processes, with càdlàg
counting paths: beyond the Poisson-process laws, every path is right-continuous with left
limits. -/
def IsUnitPoissonFamily {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ι → ℝ≥0 → Ω → ℕ) : Prop :=
  (∀ i, IsPoissonProcess (Y i) 1 P) ∧
  (∀ i, ∀ᵐ ω ∂P, IsCadlag (fun t => Y i t ω)) ∧
  iIndepFun (fun i ω => fun t => Y i t ω) P

/-- The rates of the split coupling for reaction $k$ at the state $x$ of $X$ and the state $z$
of $Z$, with intensities $\lambda_k$ and $\lambda'_k$: the common rate
$r_{0k}(x, z) = \min(\lambda_k(x), \lambda'_k(z))$ and the residual rates
$r_{1k}(x, z) = \lambda_k(x) - r_{0k}(x, z)$ of $X$ and
$r_{2k}(x, z) = \lambda'_k(z) - r_{0k}(x, z)$ of $Z$. -/
def splitRate (d R : ℕ) (rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (i : Fin 3) (k : Fin R) (x z : Fin d → ℝ) : ℝ≥0 :=
  let common := min (rate k x) (rate' k z)
  if i = 0 then common else if i = 1 then rate k x - common else rate' k z - common

/-- A split coupling of two reaction networks with reaction vectors $\zeta_k$ and intensities
$\lambda_k$ and $\lambda'_k$: the processes $X$ and $Z$ start at a common random initial state
$x_0$ in $\mathbb Z^d$, independent of three families $Y_{0k}$, $Y_{1k}$ and $Y_{2k}$ of
independent unit-rate Poisson processes with càdlàg paths, and almost surely, for every $t \ge 0$,

$$
X(t) = x_0 + \sum_k \Big[Y_{0k}\Big(\int_0^t r_{0k}(X(v), Z(v))\,dv\Big)
  + Y_{1k}\Big(\int_0^t r_{1k}(X(v), Z(v))\,dv\Big)\Big] \zeta_k,
$$

$$
Z(t) = x_0 + \sum_k \Big[Y_{0k}\Big(\int_0^t r_{0k}(X(v), Z(v))\,dv\Big)
  + Y_{2k}\Big(\int_0^t r_{2k}(X(v), Z(v))\,dv\Big)\Big] \zeta_k,
$$

where the $r_{ik}$ are the split rates. The shared family $Y_{0k}$ drives the common
reactions, and $Y_{1k}$ and $Y_{2k}$ drive the residual reactions of $X$ and $Z$. The
integrated intensities of $X$ and $Z$ are almost surely finite on every bounded interval, and
$x_0$, $X$ and $Z$ are measurable. -/
def IsSplitCoupling {Ω : Type*} [MeasurableSpace Ω] (d R : ℕ) (P : Measure Ω)
    (x₀ : Ω → Fin d → ℤ) (ζ : Fin R → Fin d → ℤ)
    (rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (X Z : Ω → ReactionPath d) (Y : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ) : Prop :=
  Measurable x₀ ∧ Measurable X ∧ Measurable Z ∧ IsUnitPoissonFamily P Y ∧
  IndepFun x₀ (fun ω => fun i t => Y i t ω) P ∧
  HasFiniteClocks d R P rate X ∧ HasFiniteClocks d R P rate' Z ∧
  (∀ᵐ ω ∂P, ∀ t, ∀ j,
    X ω t j = (x₀ ω j : ℝ) + ∑ k,
      ((Y (0, k) (intensityClock
          (fun v => splitRate d R rate rate' 0 k (X ω v) (Z ω v)) 0 t) ω +
        Y (1, k) (intensityClock
          (fun v => splitRate d R rate rate' 1 k (X ω v) (Z ω v)) 0 t) ω : ℕ) : ℝ) * ζ k j ∧
    Z ω t j = (x₀ ω j : ℝ) + ∑ k,
      ((Y (0, k) (intensityClock
          (fun v => splitRate d R rate rate' 0 k (X ω v) (Z ω v)) 0 t) ω +
        Y (2, k) (intensityClock
          (fun v => splitRate d R rate rate' 2 k (X ω v) (Z ω v)) 0 t) ω : ℕ) : ℝ) * ζ k j)

/-- A local common-reaction-path coupling at the times $s_0, s_1, \dots$ of two reaction
networks with reaction vectors $\zeta_k$ and intensities $\lambda_k$ and $\lambda'_k$: the
processes $X$ and $Z$ start at a common random initial state $x_0$ in $\mathbb Z^d$, independent
of a family $Y_{km}$ of independent unit-rate Poisson processes with càdlàg paths, one for each
reaction $k$ and interval $m$, and almost surely $X(0) = Z(0) = x_0$ and, for every $m$ and every
$t \in [s_m, s_{m+1}]$,

$$
X(t) = X(s_m) + \sum_k Y_{km}\Big(\int_{s_m}^t \lambda_k(X(v))\,dv\Big) \zeta_k,
$$

$$
Z(t) = Z(s_m) + \sum_k Y_{km}\Big(\int_{s_m}^t \lambda'_k(Z(v))\,dv\Big) \zeta_k.
$$

So each interval uses a fresh driver for each reaction, shared by $X$ and $Z$, with both internal
clocks restarted at its left endpoint; the equations include the right endpoint to identify the
next initial state. The integrated intensities of $X$ and $Z$ are almost surely finite on every
bounded interval, and $x_0$, $X$ and $Z$ are measurable. -/
def IsLocalCRPCoupling {Ω : Type*} [MeasurableSpace Ω] (d R : ℕ) (P : Measure Ω)
    (x₀ : Ω → Fin d → ℤ) (ζ : Fin R → Fin d → ℤ)
    (rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0) (s : ℕ → ℝ≥0)
    (X Z : Ω → ReactionPath d) (Y : Fin R × ℕ → ℝ≥0 → Ω → ℕ) : Prop :=
  Measurable x₀ ∧ Measurable X ∧ Measurable Z ∧ IsUnitPoissonFamily P Y ∧
  IndepFun x₀ (fun ω => fun i t => Y i t ω) P ∧
  HasFiniteClocks d R P rate X ∧ HasFiniteClocks d R P rate' Z ∧
  (∀ᵐ ω ∂P, (∀ j, X ω 0 j = (x₀ ω j : ℝ) ∧ Z ω 0 j = (x₀ ω j : ℝ)) ∧
    ∀ m, ∀ t ∈ Icc (s m) (s (m + 1)), ∀ j,
      X ω t j = X ω (s m) j + ∑ k,
        (Y (k, m) (intensityClock (fun v => rate k (X ω v)) (s m) t) ω : ℝ) * ζ k j ∧
      Z ω t j = Z ω (s m) j + ∑ k,
        (Y (k, m) (intensityClock (fun v => rate' k (Z ω v)) (s m) t) ω : ℝ) * ζ k j)

end WantedExt.Biology.LocalCommonReactionPathWanted
