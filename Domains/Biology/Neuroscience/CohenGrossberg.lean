/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# The Lyapunov function of a Cohen–Grossberg competitive network

For a finite Cohen–Grossberg system satisfying `StandingHypotheses`, with continuously
differentiable signal functions on `(0, ∞)` and positive lower integration limits,
`hasDerivAt_lyapunov` computes the derivative of the Lyapunov function along a solution at any
time at which every coordinate is positive. The derivative is a sum of nonpositive terms.

## References

* Michael A. Cohen and Stephen Grossberg, *Absolute stability of global pattern formation and
  parallel memory storage by competitive neural networks*, IEEE Transactions on Systems, Man,
  and Cybernetics SMC-13(5) (1983), 815–826. Eq. (1) and hypotheses a)–d), p. 819;
  Eqs. (21)–(22), p. 818; Proposition 1 and Eq. (39), and the positive lower limits of
  Proposition 2, p. 820. https://sites.bu.edu/steveg/files/2016/06/CohGro1983IEEE.pdf
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.CohenGrossbergWanted

open MeasureTheory Set

variable {ι : Type*} [Fintype ι]

/-- The vector field of the Cohen–Grossberg system (Eq. (1)):
`x_i' = a_i(x_i) [b_i(x_i) - ∑_k c_ik d_k(x_k)]`. -/
noncomputable def field (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => a i (x i) * (b i (x i) - ∑ k, C i k * d k (x k))

/-- The Cohen–Grossberg Lyapunov function with lower limits `λ_i` (Eqs. (21)–(22) and
Proposition 2): `V(x) = -∑_i ∫_{λ_i}^{x_i} b_i d_i' + (1/2) ∑_{j,k} c_jk d_j(x_j) d_k(x_k)`. -/
noncomputable def lyapunov (b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (lowerLimit : ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  -(∑ i, ∫ ξ in lowerLimit i..x i, b i ξ * deriv (d i) ξ) +
    (1 / 2) * ∑ j, ∑ k, C j k * d j (x j) * d k (x k)

/-- **Coordinate velocity via matrix multiplication.** The interaction input to coordinate `i`
is the `i`th entry of the product of `C` with the vector of signal values. -/
theorem field_apply (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    field a b d C x i = a i (x i) * (b i (x i) - C.mulVec (fun k => d k (x k)) i) := rfl

/-- **Lyapunov function as an integral term plus a quadratic form.** The interaction energy is
half the dot product of the signal vector with its image under `C`. -/
theorem lyapunov_eq (b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) (lowerLimit x : ι → ℝ) :
    lyapunov b d C lowerLimit x =
      -(∑ i, ∫ ξ in lowerLimit i..x i, b i ξ * deriv (d i) ξ) +
        (1 / 2) * dotProduct (fun i => d i (x i)) (C.mulVec fun i => d i (x i)) := by
  simp only [lyapunov, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm]

/-- Hypotheses a)–d) of Theorem 1 of Cohen and Grossberg (1983): `C` is symmetric with
nonnegative entries; each `a_i` is continuous on `[0, ∞)` and positive on `(0, ∞)`; each `b_i`
is continuous on `(0, ∞)`; each `d_i` is nonnegative, differentiable and nondecreasing on
`[0, ∞)`. The source's c) states `d_i(ξ) ≥ 0` for every real `ξ`; here nonnegativity is assumed
only on the modeled ray `[0, ∞)`. -/
structure StandingHypotheses (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ) : Prop where
  symm : ∀ i j, C i j = C j i
  nonneg : ∀ i j, 0 ≤ C i j
  continuousOn_a : ∀ i, ContinuousOn (a i) (Set.Ici 0)
  pos_a : ∀ i ξ, 0 < ξ → 0 < a i ξ
  continuousOn_b : ∀ i, ContinuousOn (b i) (Set.Ioi 0)
  nonneg_d : ∀ i ξ, 0 ≤ ξ → 0 ≤ d i ξ
  differentiableOn_d : ∀ i, DifferentiableOn ℝ (d i) (Set.Ici 0)
  monotoneOn_d : ∀ i, MonotoneOn (d i) (Set.Ici 0)

/-- **The Lyapunov identity** (Cohen and Grossberg 1983, Proposition 1, Eqs. (21)–(22), with
the lower limits of Proposition 2). Assume hypotheses a)–d) (`StandingHypotheses`) and that each
`d_i` is continuously differentiable on `(0, ∞)`. Let `λ_i > 0`, and let `x` be a solution of
Eq. (1) at time `t` (`x` has derivative `field (x t)` at `t`) with every coordinate of `x t`
positive. Then `t ↦ V(x t)` has derivative
`-∑_i a_i(x_i) d_i'(x_i) [b_i(x_i) - ∑_k c_ik d_k(x_k)]²` at `t`, and this derivative is `≤ 0`.

Source: Cohen and Grossberg (1983), Proposition 1. -/
theorem hasDerivAt_lyapunov (a b d : ι → ℝ → ℝ) (C : Matrix ι ι ℝ)
    (hstd : StandingHypotheses a b d C) (hd : ∀ i, ContDiffOn ℝ 1 (d i) (Set.Ioi 0))
    (lowerLimit : ι → ℝ) (hlow : ∀ i, 0 < lowerLimit i) (x : ℝ → ι → ℝ) (t : ℝ)
    (hx : HasDerivAt x (field a b d C (x t)) t) (hxt : ∀ i, 0 < x t i) :
    HasDerivAt (fun s => lyapunov b d C lowerLimit (x s))
        (-∑ i, a i (x t i) * deriv (d i) (x t i) *
          (b i (x t i) - ∑ k, C i k * d k (x t k)) ^ 2) t ∧
      -∑ i, a i (x t i) * deriv (d i) (x t i) *
          (b i (x t i) - ∑ k, C i k * d k (x t k)) ^ 2 ≤ 0 := by
  classical
  let v := field a b d C (x t)
  let p (i : ι) := deriv (d i) (x t i)
  let z (s : ℝ) (i : ι) := d i (x s i)
  have hcoord (i : ι) : HasDerivAt (fun s => x s i) (v i) t := (hasDerivAt_pi.mp hx) i
  have hz (i : ι) : HasDerivAt (fun s => z s i) (p i * v i) t := by
    have hdi := (hd i).differentiableOn one_ne_zero (x t i) (hxt i)
    exact (hdi.differentiableAt (isOpen_Ioi.mem_nhds (hxt i))).hasDerivAt.comp t (hcoord i)
  have hint (i : ι) : HasDerivAt (fun s => ∫ ξ in lowerLimit i..x s i, b i ξ * deriv (d i) ξ)
      (b i (x t i) * p i * v i) t := by
    have hc : ContinuousOn (fun ξ => b i ξ * deriv (d i) ξ) (Ioi 0) :=
      (hstd.continuousOn_b i).mul ((hd i).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
    have hsub : uIcc (lowerLimit i) (x t i) ⊆ Ioi (0 : ℝ) := by
      intro ξ hξ
      exact (lt_min (hlow i) (hxt i)).trans_le hξ.1
    have hct := hc.continuousAt (isOpen_Ioi.mem_nhds (hxt i))
    exact (intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc _ (hxt i)) hct).comp t (hcoord i)
  have hprod (j k : ι) : HasDerivAt (fun s => C j k * z s j * z s k)
      (C j k * (p j * v j) * z t k + C j k * z t j * (p k * v k)) t :=
    ((hz j).const_mul (C j k)).mul (hz k)
  -- Symmetry makes the two terms from the product rule have the same sum.
  have hswap : (∑ j, ∑ k, C j k * z t j * (p k * v k)) =
      ∑ j, ∑ k, C j k * (p j * v j) * z t k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hstd.symm k j]
    ring
  have hquad : (1 / 2 : ℝ) *
      (∑ j, ∑ k, (C j k * (p j * v j) * z t k + C j k * z t j * (p k * v k))) =
      ∑ j, (p j * v j) * ∑ k, C j k * z t k := by
    calc
      _ = ∑ j, ∑ k, C j k * (p j * v j) * z t k := by
        simp only [Finset.sum_add_distrib, hswap]
        ring
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  have hvalue : -(∑ i, b i (x t i) * p i * v i) +
      (∑ i, (p i * v i) * ∑ k, C i k * z t k) =
      -∑ i, a i (x t i) * p i * (b i (x t i) - ∑ k, C i k * z t k) ^ 2 := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [v, z]
    rw [field_apply, Matrix.mulVec_apply_eq_sum]
    ring
  constructor
  · have hI := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hint i
    have hQ := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hprod j k
    rw [← hvalue, ← hquad]
    simpa only [lyapunov_eq, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum,
      mul_assoc, mul_comm, mul_left_comm, z] using hI.fun_neg.fun_add (hQ.const_mul (1 / 2))
  · refine neg_nonpos.mpr (Finset.sum_nonneg fun i _ => ?_)
    have hp : 0 ≤ deriv (d i) (x t i) := by
      rw [← derivWithin_of_isOpen isOpen_Ioi (hxt i)]
      exact ((hstd.monotoneOn_d i).mono Ioi_subset_Ici_self).derivWithin_nonneg
    exact mul_nonneg (mul_nonneg (hstd.pos_a i _ (hxt i)).le hp) (sq_nonneg _)

end WantedExt.Biology.Neuroscience.CohenGrossbergWanted
