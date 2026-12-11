/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Differentiation on `C¹([0,1])` is closed but unbounded

Equip $C([0,1])$ with the supremum norm. The graph of $D:f\mapsto f'$, defined on continuously
differentiable functions, is the set of pairs $(f,g)$ of continuous functions such that $f$ has
derivative $g(x)$ within $[0,1]$ at every $x\in[0,1]$. By the fundamental theorem of calculus
this is the set of pairs with $f(x)=f(0)+\int_0^xg$ for all $x$, an intersection of closed sets.
The monomials $x^{n+1}$ have norm one while their derivatives have norm $n+1$, so $D$ is not
bounded.
-/

public section

open Set MeasureTheory

namespace ClosedUnboundedDerivative

local notation "I" => Icc (0 : ℝ) 1

/-- Extension of a continuous function on `[0, 1]` to the line, constant outside. -/
private noncomputable abbrev ext (f : C(I, ℝ)) : ℝ → ℝ := IccExtend zero_le_one f

private theorem continuous_ext (f : C(I, ℝ)) : Continuous (ext f) :=
  f.continuous.Icc_extend'

private theorem norm_ext_le (f : C(I, ℝ)) (x : ℝ) : ‖ext f x‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

/-- Membership in the graph, in integral form. -/
private theorem hasDerivWithinAt_iff (f g : C(I, ℝ)) :
    (∀ x ∈ I, HasDerivWithinAt (ext f) (ext g x) I x) ↔
      ∀ x ∈ I, ext f x = ext f 0 + ∫ t in (0 : ℝ)..x, ext g t := by
  constructor
  · intro h x hx
    have hcont : ContinuousOn (ext f) (Icc 0 x) := (continuous_ext f).continuousOn
    have hderiv : ∀ y ∈ Ioo 0 x, HasDerivWithinAt (ext f) (ext g y) (Ioi y) y := fun y hy ↦ by
      have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
      exact ((h y (Ioo_subset_Icc_self hyI)).hasDerivAt
        (Icc_mem_nhds hyI.1 hyI.2)).hasDerivWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1 hcont hderiv
      ((continuous_ext g).intervalIntegrable _ _)]
    ring
  · intro h x hx
    have hd : HasDerivAt (fun u ↦ ext f 0 + ∫ t in (0 : ℝ)..u, ext g t) (ext g x) x :=
      (intervalIntegral.integral_hasDerivAt_right ((continuous_ext g).intervalIntegrable _ _)
        ((continuous_ext g).stronglyMeasurableAtFilter _ _)
        (continuous_ext g).continuousAt).const_add _
    exact hd.hasDerivWithinAt.congr (fun y hy ↦ h y hy) (h x hx)

/-- The integral `∫₀ˣ g` is Lipschitz in `g` for the supremum norm. -/
private theorem continuous_integral (x : ℝ) :
    Continuous fun g : C(I, ℝ) ↦ ∫ t in (0 : ℝ)..x, ext g t := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨|x|, abs_nonneg x⟩) fun g h ↦ ?_).continuous
  rw [Real.dist_eq, ← intervalIntegral.integral_sub ((continuous_ext g).intervalIntegrable _ _)
    ((continuous_ext h).intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := fun t ↦ ext g t - ext h t) (C := dist g h) fun t _ ↦ by
      have : ext g t - ext h t = ext (g - h) t := by simp [ext, IccExtend]
      rw [this, dist_eq_norm]
      exact norm_ext_le _ _
  rw [Real.norm_eq_abs, sub_zero, mul_comm] at this
  exact this

/-- **Differentiation on $C^1([0,1])$ is a closed but unbounded operator.** In
$C([0,1])\times C([0,1])$ with the supremum norms, the graph of $f\mapsto f'$, namely the pairs
$(f,g)$ such that $f$ has derivative $g(x)$ within $[0,1]$ at every $x\in[0,1]$, is closed;
and there is no constant $C$ with $\|g\|\le C\|f\|$ for all pairs $(f,g)$ in it.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.13, p. 194, https://bass.math.uconn.edu/, for $D:C^1([0,1])\to C([0,1])$, where
closedness (Exercise 18.12(2)) concerns limits in $X\times Y$ whose first component is already
$C^1$. Closedness of the graph in $C([0,1])\times C([0,1])$, which also yields the $C^1$
regularity of a merely continuous limit, and the proof are derived here. -/
theorem isClosed_graph_and_not_bounded :
    IsClosed {p : C(I, ℝ) × C(I, ℝ) | ∀ x ∈ I,
        HasDerivWithinAt (IccExtend zero_le_one p.1) (IccExtend zero_le_one p.2 x) I x} ∧
      ¬ ∃ C : ℝ, ∀ p : C(I, ℝ) × C(I, ℝ), (∀ x ∈ I,
        HasDerivWithinAt (IccExtend zero_le_one p.1) (IccExtend zero_le_one p.2 x) I x) →
          ‖p.2‖ ≤ C * ‖p.1‖ := by
  constructor
  · -- the integral characterisation is an intersection of closed sets
    have : {p : C(I, ℝ) × C(I, ℝ) | ∀ x ∈ I,
        HasDerivWithinAt (IccExtend zero_le_one p.1) (IccExtend zero_le_one p.2 x) I x} =
        ⋂ x ∈ I, {p : C(I, ℝ) × C(I, ℝ) |
          ext p.1 x = ext p.1 0 + ∫ t in (0 : ℝ)..x, ext p.2 t} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      exact hasDerivWithinAt_iff p.1 p.2
    rw [this]
    refine isClosed_biInter fun x _ ↦ isClosed_eq ?_ ?_
    · exact (continuous_eval_const (projIcc 0 1 zero_le_one x)).comp continuous_fst
    · exact ((continuous_eval_const (projIcc 0 1 zero_le_one 0)).comp continuous_fst).add
        ((continuous_integral x).comp continuous_snd)
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |C|
    let f : C(I, ℝ) := ⟨fun x ↦ (x : ℝ) ^ (n + 1), by fun_prop⟩
    let g : C(I, ℝ) := ⟨fun x ↦ (n + 1 : ℝ) * (x : ℝ) ^ n, by fun_prop⟩
    have hmem : ∀ x ∈ I, HasDerivWithinAt (IccExtend zero_le_one f)
        (IccExtend zero_le_one g x) I x := fun x hx ↦ by
      have hd := (hasDerivAt_pow (n + 1) x).hasDerivWithinAt (s := I)
      have e : IccExtend zero_le_one g x = ((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1) := by
        rw [IccExtend_of_mem _ _ hx, Nat.add_sub_cancel]; push_cast; rfl
      rw [e]
      exact hd.congr (fun y hy ↦ by rw [IccExtend_of_mem _ _ hy]; rfl)
        (by rw [IccExtend_of_mem _ _ hx]; rfl)
    have hf : ‖f‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
      simp only [f, ContinuousMap.coe_mk, norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [x.2.1], x.2.2⟩)
    have hg : (n + 1 : ℝ) ≤ ‖g‖ := by
      have := g.norm_coe_le_norm ⟨1, zero_le_one, le_rfl⟩
      simpa [g, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)] using this
    have := hC (f, g) hmem
    have hCf : C * ‖f‖ ≤ |C| := by
      calc C * ‖f‖ ≤ |C| * ‖f‖ := by gcongr; exact le_abs_self C
        _ ≤ |C| * 1 := by gcongr
        _ = |C| := mul_one _
    linarith

end ClosedUnboundedDerivative
