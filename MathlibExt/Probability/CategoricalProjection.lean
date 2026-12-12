/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Integration.RiemannPartition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Prod

/-! # Categorical projection onto a fixed grid

The categorical projection of categorical distributional reinforcement learning (Bellemare,
Dabney and Munos, 2017; Rowland, Bellemare, Dabney, Munos and Teh, 2018) maps a law on the real
line to a law on a fixed finite grid: each atom's mass is split between the two neighbouring grid
points by linear interpolation, and mass outside the grid goes to the nearest endpoint. The split
is given by hat functions. The grid is a partition `P : Partition a b` of `[a, b]`
(`MathlibExt.Analysis.Integration.Partition`), with `K = P.n + 1 ≥ 1` points
`a = P.points 0 < ⋯ < P.points (Fin.last P.n) = b`.

## Main definitions

* `gridHat`: the hat functions of a grid.
* `categoricalProj`: the categorical projection of a Borel probability measure on `ℝ`.
* `categoricalProjMeasure`: the same formula for every measure on `ℝ`.
* `gridMeasures`: the probability measures on the grid.

## Main statements

* `sum_gridHat`: the hat functions sum to `1`.
* `categoricalProj_mem_gridMeasures`: the projection is a probability measure on the grid.
* `categoricalProjMeasure_dirac_of_le_left`, `categoricalProjMeasure_dirac_of_mem_Ioc`,
  `categoricalProjMeasure_dirac_of_right_lt`: the projection of a Dirac mass.
* `categoricalProjMeasure_finsetSum`, `categoricalProjMeasure_bind`: the projection respects
  finite mixtures and integrals of measures.
* `cdf_categoricalProj_of_lt_left`, `cdf_categoricalProj_of_mem_Ico`,
  `cdf_categoricalProj_of_right_le`: the distribution function of a projection.

## Implementation notes

The hat functions are differences of clamped ramps, `h_i = r_{i-1} - r_i`, where the ramp `r_j`
of the gap `[z_j, z_{j+1}]` is `0` up to `z_j`, linear on the gap and `1` from `z_{j+1}` on. The
P1 hat functions of `MathlibExt.Analysis.ODE.FiniteElement1D` are the same functions for a mesh of
`[0, 1]`, defined through the P1 interpolant of that module's boundary value problem; a grid here
is a partition of any `[a, b]`, one point included.

## References

* M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement
  Learning*, ICML 2017, arXiv:1707.06887v1, Sections 4.1 and 4.2.
* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Sections 3.1 and 3.3
  and Proposition 6.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.Probability.CategoricalProjection

open MathlibExt.Analysis.Integration

variable {a b : ℝ} (P : Partition a b)

/-- **Hat functions of a grid.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real
numbers. For $i = 1, \dots, K$ the hat function $h_i : \mathbb{R} \to [0,1]$ is

$$h_i(w) = \begin{cases} \dfrac{w - z_{i-1}}{z_i - z_{i-1}} & w \in [z_{i-1}, z_i], \ i > 1, \\
  \dfrac{z_{i+1} - w}{z_{i+1} - z_i} & w \in [z_i, z_{i+1}], \ i < K, \\
  1 & w \le z_1 \text{ and } i = 1, \text{ or } w \ge z_K \text{ and } i = K, \\
  0 & \text{otherwise,} \end{cases}$$

where every denominator is positive because the grid is strictly increasing.

In Lean the grid is a partition `P : Partition a b` of $[a, b]$
(`MathlibExt.Analysis.Integration.Partition`), with the $K =$ `P.n + 1` points `P.points i` for
`i : Fin (P.n + 1)`, `P.points 0 = a` and `P.points (Fin.last P.n) = b`. Here `gridHat P i w` is
$h_{i+1}(w)$; its values lie in $[0, 1]$ (`gridHat_nonneg`, `gridHat_le_one`), it is continuous
(`continuous_gridHat`), and the hat functions sum to $1$ (`sum_gridHat`).

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Proposition 6 (p. 10),
which defines $h_{z_i}$ by the same cases, "the (possibly asymmetric) hat function centered in
$z_i$". -/
noncomputable def gridHat (i : Fin (P.n + 1)) (w : ℝ) : ℝ :=
  if w ≤ P.points i then
    if hi : i = 0 then 1
    else if P.points (i.pred hi).castSucc ≤ w then
      (w - P.points (i.pred hi).castSucc) / (P.points i - P.points (i.pred hi).castSucc)
    else 0
  else
    if hi : i = Fin.last P.n then 1
    else if w ≤ P.points (i.castPred hi).succ then
      (P.points (i.castPred hi).succ - w) / (P.points (i.castPred hi).succ - P.points i)
    else 0

/- The ramp of the gap `j`: `0` up to `z j`, linear on the gap, `1` from `z (j + 1)` on. -/
private noncomputable def ramp (j : Fin P.n) (w : ℝ) : ℝ :=
  max 0 (min 1 ((w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc)))

private lemma gap_pos (j : Fin P.n) : 0 < P.points j.succ - P.points j.castSucc :=
  sub_pos.2 (P.ordered Fin.castSucc_lt_succ)

private lemma ramp_of_le (j : Fin P.n) {w : ℝ} (hw : w ≤ P.points j.castSucc) : ramp P j w = 0 := by
  have h := gap_pos P j
  have : (w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h.le
  simp only [ramp]
  rw [max_eq_left]
  exact (min_le_right _ _).trans this

private lemma ramp_of_ge (j : Fin P.n) {w : ℝ} (hw : P.points j.succ ≤ w) : ramp P j w = 1 := by
  have h := gap_pos P j
  have : 1 ≤ (w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc) := by
    rw [le_div_iff₀ h]; linarith
  simp only [ramp, min_eq_left this]
  exact max_eq_right zero_le_one

private lemma ramp_of_mem (j : Fin P.n) {w : ℝ} (hw₁ : P.points j.castSucc ≤ w)
    (hw₂ : w ≤ P.points j.succ) :
    ramp P j w = (w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc) := by
  have h := gap_pos P j
  have h0 : 0 ≤ (w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc) :=
    div_nonneg (by linarith) h.le
  have h1 : (w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc) ≤ 1 := by
    rw [div_le_iff₀ h]; linarith
  simp only [ramp, min_eq_right h1, max_eq_right h0]

/- The left part of a hat: `1` for the first point, else the ramp of the gap on its left. -/
private noncomputable def leftPart (i : Fin (P.n + 1)) (w : ℝ) : ℝ :=
  if hi : i = 0 then 1 else ramp P (i.pred hi) w

/- The right part of a hat: `0` for the last point, else the ramp of the gap on its right. -/
private noncomputable def rightPart (i : Fin (P.n + 1)) (w : ℝ) : ℝ :=
  if hi : i = Fin.last P.n then 0 else ramp P (i.castPred hi) w

private lemma leftPart_of_lt {i : Fin (P.n + 1)} {w : ℝ}
    (hw : P.points i < w) : leftPart P i w = 1 := by
  unfold leftPart
  split_ifs with hi
  · rfl
  · exact ramp_of_ge P _ (by rw [Fin.succ_pred]; exact hw.le)

private lemma rightPart_of_le {i : Fin (P.n + 1)} {w : ℝ}
    (hw : w ≤ P.points i) : rightPart P i w = 0 :=
by
  unfold rightPart
  split_ifs with hi
  · rfl
  · exact ramp_of_le P _ (by rw [Fin.castSucc_castPred]; exact hw)

private lemma gridHat_eq_sub (i : Fin (P.n + 1)) (w : ℝ) :
    gridHat P i w = leftPart P i w - rightPart P i w := by
  by_cases hw : w ≤ P.points i
  · rw [rightPart_of_le P hw, sub_zero]
    simp only [gridHat, hw, ↓reduceIte, leftPart]
    split_ifs with hi hl
    · rfl
    · have h := ramp_of_mem P (i.pred hi) hl (by rw [Fin.succ_pred]; exact hw)
      rw [Fin.succ_pred] at h
      exact h.symm
    · exact (ramp_of_le P _ (not_le.1 hl).le).symm
  · replace hw : P.points i < w := not_le.1 hw
    rw [leftPart_of_lt P hw]
    simp only [gridHat, not_le.2 hw, ↓reduceIte, rightPart]
    split_ifs with hi hr
    · ring
    · have h := ramp_of_mem P (i.castPred hi) (by rw [Fin.castSucc_castPred]; exact hw.le) hr
      rw [Fin.castSucc_castPred] at h
      rw [h]
      have hpos : 0 < P.points (i.castPred hi).succ - P.points i := by
        have := gap_pos P (i.castPred hi)
        rwa [Fin.castSucc_castPred] at this
      field_simp
      ring
    · rw [ramp_of_ge P _ (not_le.1 hr).le]; ring

/-- **The hat functions of a grid sum to one.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of
$K \ge 1$ real numbers. Its hat functions $h_1, \dots, h_K$ (`gridHat`) satisfy
$\sum_{i=1}^K h_i(w) = 1$ for every $w \in \mathbb{R}$. -/
theorem sum_gridHat (w : ℝ) : ∑ i, gridHat P i w = 1 := by
  simp only [gridHat_eq_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [leftPart, rightPart, Fin.succ_ne_zero, Fin.castSucc_ne_last]

private lemma ramp_nonneg (j : Fin P.n) (w : ℝ) : 0 ≤ ramp P j w := le_max_left _ _

private lemma ramp_le_one (j : Fin P.n) (w : ℝ) : ramp P j w ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma continuous_ramp (j : Fin P.n) : Continuous (ramp P j) := by
  unfold ramp; fun_prop

theorem gridHat_nonneg (i : Fin (P.n + 1)) (w : ℝ) : 0 ≤ gridHat P i w := by
  rw [gridHat_eq_sub]
  by_cases hw : w ≤ P.points i
  · rw [rightPart_of_le P hw, sub_zero]
    unfold leftPart; split_ifs
    · exact zero_le_one
    · exact ramp_nonneg P _ _
  · rw [leftPart_of_lt P (not_le.1 hw), sub_nonneg]
    unfold rightPart; split_ifs
    · exact zero_le_one
    · exact ramp_le_one P _ _

theorem gridHat_le_one (i : Fin (P.n + 1)) (w : ℝ) : gridHat P i w ≤ 1 := by
  rw [gridHat_eq_sub]
  by_cases hw : w ≤ P.points i
  · rw [rightPart_of_le P hw, sub_zero]
    unfold leftPart; split_ifs
    · exact le_rfl
    · exact ramp_le_one P _ _
  · rw [leftPart_of_lt P (not_le.1 hw), sub_le_self_iff]
    unfold rightPart; split_ifs
    · exact le_rfl
    · exact ramp_nonneg P _ _

theorem continuous_gridHat (i : Fin (P.n + 1)) : Continuous (gridHat P i) := by
  have : gridHat P i = fun w ↦ leftPart P i w - rightPart P i w := funext (gridHat_eq_sub P i)
  rw [this]
  unfold leftPart rightPart
  split_ifs
  · exact continuous_const.sub continuous_const
  · exact continuous_const.sub (continuous_ramp P _)
  · exact (continuous_ramp P _).sub continuous_const
  · exact (continuous_ramp P _).sub (continuous_ramp P _)

/-- **Categorical projection of a measure.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of
$K \ge 1$ real numbers, with hat functions $h_1, \dots, h_K$ (`gridHat`). The categorical
projection of a measure $\mu$ on the Borel sets of $\mathbb{R}$, finite or not, is the measure

$$\Pi_{\mathcal{C}} \mu = \sum_{i=1}^K \Bigl( \int h_i \, d\mu \Bigr) \delta_{z_i},$$

with the integrals in $[0, \infty]$.

In Lean the masses are the lower integrals `∫⁻ w, ENNReal.ofReal (gridHat P i w) ∂μ`. On probability
measures it is `categoricalProj`. It respects finite mixtures and integrals of measures
(`categoricalProjMeasure_finsetSum`, `categoricalProjMeasure_bind`), and its values on Dirac masses
are `categoricalProjMeasure_dirac_of_le_left`, `categoricalProjMeasure_dirac_of_mem_Ioc` and
`categoricalProjMeasure_dirac_of_right_lt`.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, which defines
$\Pi_{\mathcal{C}}$ on Dirac masses by its equation (7), "and extended affinely to finite mixtures
of Dirac measures" (Section 3.3, p. 5); the formula for measures that are not probability measures
is derived here. -/
noncomputable def categoricalProjMeasure (μ : Measure ℝ) : Measure ℝ :=
  ∑ i, (∫⁻ w, ENNReal.ofReal (gridHat P i w) ∂μ) • Measure.dirac (P.points i)

theorem categoricalProjMeasure_apply (μ : Measure ℝ) (s : Set ℝ) :
    categoricalProjMeasure P μ s = ∑ i, (∫⁻ w, ENNReal.ofReal (gridHat P i w) ∂μ)
      * s.indicator 1 (P.points i) := by
  simp [categoricalProjMeasure, Measure.dirac_apply]

theorem categoricalProjMeasure_univ (μ : Measure ℝ) : categoricalProjMeasure P μ univ = μ univ := by
  rw [categoricalProjMeasure_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← lintegral_finsetSum _ fun i _ ↦ (continuous_gridHat P i).measurable.ennreal_ofReal]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ gridHat_nonneg P i _, sum_gridHat]
  simp

/-- **Categorical projection onto a fixed grid.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of
$K \ge 1$ real numbers. For $i = 1, \dots, K$ let $h_i : \mathbb{R} \to [0,1]$ be the hat function

$$h_i(w) = \begin{cases} \dfrac{w - z_{i-1}}{z_i - z_{i-1}} & w \in [z_{i-1}, z_i], \ i > 1, \\
  \dfrac{z_{i+1} - w}{z_{i+1} - z_i} & w \in [z_i, z_{i+1}], \ i < K, \\
  1 & w \le z_1 \text{ and } i = 1, \text{ or } w \ge z_K \text{ and } i = K, \\
  0 & \text{otherwise,} \end{cases}$$

where every denominator is positive because the grid is strictly increasing. The categorical
projection of a Borel probability measure $\nu$ on $\mathbb{R}$ is

$$\Pi_{\mathcal{C}} \nu = \sum_{i=1}^K \Bigl( \int h_i \, d\nu \Bigr) \delta_{z_i}.$$

In Lean the grid is a partition `P : Partition a b` of $[a, b]$
(`MathlibExt.Analysis.Integration.Partition`), with the $K =$ `P.n + 1` points `P.points i` for
`i : Fin (P.n + 1)`, `P.points 0 = a` and `P.points (Fin.last P.n) = b`. The projection is
`categoricalProj P ν` for `ν : ProbabilityMeasure ℝ`; its measure is `categoricalProjMeasure P ν`
(`coe_categoricalProj`). It is a probability measure because the hat functions sum to $1$
(`sum_gridHat`), and it lies on the grid (`categoricalProj_mem_gridMeasures`). Its distribution
function is given by `cdf_categoricalProj_of_lt_left`, `cdf_categoricalProj_of_mem_Ico` and
`cdf_categoricalProj_of_right_le`.

Rowland, Bellemare, Dabney, Munos and Teh define $\Pi_{\mathcal{C}}$ on Dirac masses by their
equation (7), "and extended affinely to finite mixtures of Dirac measures" (Section 3.3, p. 5), and
give the hat-function form: "Then defining
$\Pi_{\mathcal{C}} \nu = \sum_{i=1}^K \mathbb{E}_{w \sim \nu}[h_{z_i}(w)] \delta_{z_i}$ for all
probability distributions $\nu \in \mathscr{P}(\mathbb{R})$, is consistent with the earlier
definition in (7) for mixtures of Diracs." (Proposition 6, p. 10). Their grid is "some fixed set of
equally-spaced supports $z_1 < \cdots < z_K$" (Section 3.1, p. 4), and that of Bellemare, Dabney and
Munos is equally spaced from $V_{\text{MIN}}$ to $V_{\text{MAX}}$ (Sections 4.1 and 4.2, eq. (7));
the grid here need not be equally spaced.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Sections 3.1 (p. 4) and
3.3 (p. 5) and Proposition 6 (p. 10); M. G. Bellemare, W. Dabney and R. Munos, *A Distributional
Perspective on Reinforcement Learning*, ICML 2017, arXiv:1707.06887v1, Sections 4.1 and 4.2. -/
noncomputable def categoricalProj (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨categoricalProjMeasure P ν, ⟨by rw [categoricalProjMeasure_univ]; exact measure_univ⟩⟩

@[simp] theorem coe_categoricalProj (ν : ProbabilityMeasure ℝ) :
    (categoricalProj P ν : Measure ℝ) = categoricalProjMeasure P ν :=
  rfl

/- The masses of `categoricalProj P ν` are the Bochner integrals `∫ w, gridHat P i w ∂ν`; the
definition uses the equal lower integrals. -/
theorem categoricalProj_eq_sum_integral (ν : ProbabilityMeasure ℝ) :
    (categoricalProj P ν : Measure ℝ) =
      ∑ i, ENNReal.ofReal (∫ w, gridHat P i w ∂(ν : Measure ℝ)) • Measure.dirac (P.points i) := by
  rw [coe_categoricalProj, categoricalProjMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_bound (continuous_gridHat P i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gridHat_nonneg P i w)]
    exact gridHat_le_one P i w
  · exact Filter.Eventually.of_forall fun w ↦ gridHat_nonneg P i w

/-- **Probability measures on a grid.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$
real numbers. The set $\mathscr{P}_{\mathcal{C}}$ consists of the Borel probability measures $\nu$
on $\mathbb{R}$ with $\nu(\mathbb{R} \setminus \{z_1, \dots, z_K\}) = 0$, the probability measures
on the grid.

In Lean it is `gridMeasures P`, a set of `ProbabilityMeasure ℝ`, for `P : Partition a b`.

Rowland, Bellemare, Dabney, Munos and Teh write $\mathcal{P}$ for this family on a fixed
*equally spaced* grid (Section 3.1, p. 4). The grid here need not be equally spaced.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 3.1 (p. 4). -/
def gridMeasures : Set (ProbabilityMeasure ℝ) :=
  {ν | (ν : Measure ℝ) (range P.points)ᶜ = 0}

/-- **A categorical projection lies on its grid.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of
$K \ge 1$ real numbers. For every Borel probability measure $\nu$ on $\mathbb{R}$, the categorical
projection $\Pi_{\mathcal{C}} \nu$ (`categoricalProj`) is a probability measure on
$\{z_1, \dots, z_K\}$: it lies in $\mathscr{P}_{\mathcal{C}}$ (`gridMeasures`). -/
theorem categoricalProj_mem_gridMeasures (ν : ProbabilityMeasure ℝ) :
    categoricalProj P ν ∈ gridMeasures P := by
  change categoricalProjMeasure P ν (range P.points)ᶜ = 0
  rw [categoricalProjMeasure_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [indicator_of_notMem (by simp), mul_zero]

theorem categoricalProjMeasure_zero : categoricalProjMeasure P 0 = 0 := by
  simp [categoricalProjMeasure]

/- The projection of a sum of measures is the sum of their projections. -/
theorem categoricalProjMeasure_add (μ ν : Measure ℝ) :
    categoricalProjMeasure P (μ + ν) = categoricalProjMeasure P μ + categoricalProjMeasure P ν := by
  ext s
  simp only [add_apply, categoricalProjMeasure_apply, lintegral_add_measure, add_mul,
    Finset.sum_add_distrib]

/- The projection of `c • μ` is `c` times the projection of `μ`, for `c ∈ [0, ∞]`. -/
theorem categoricalProjMeasure_smul (c : ℝ≥0∞) (μ : Measure ℝ) :
    categoricalProjMeasure P (c • μ) = c • categoricalProjMeasure P μ := by
  ext s
  simp only [smul_apply, categoricalProjMeasure_apply, lintegral_smul_measure, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- **The categorical projection respects finite mixtures.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For a finite family of measures $\mu_j$
on the Borel sets of $\mathbb{R}$ and weights $c_j \in [0, \infty]$,

$$\Pi_{\mathcal{C}} \Bigl( \sum_j c_j \mu_j \Bigr) = \sum_j c_j \, \Pi_{\mathcal{C}} \mu_j,$$

with $\Pi_{\mathcal{C}}$ the categorical projection of measures (`categoricalProjMeasure`). For
probability measures $\nu_j$ and weights $p_j \ge 0$ summing to $1$, this is the projection of a
mixture.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Section 3.3 (p. 5), where
$\Pi_{\mathcal{C}}$ is "extended affinely to finite mixtures of Dirac measures"; the statement for
all measures is derived here. -/
theorem categoricalProjMeasure_finsetSum {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0∞)
    (μ : ι → Measure ℝ) :
    categoricalProjMeasure P (∑ j ∈ s, c j • μ j)
      = ∑ j ∈ s, c j • categoricalProjMeasure P (μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [categoricalProjMeasure_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, categoricalProjMeasure_add,
        categoricalProjMeasure_smul, ih]

private lemma measurable_lintegral_gridHat (i : Fin (P.n + 1)) :
    Measurable fun μ : Measure ℝ ↦ ∫⁻ w, ENNReal.ofReal (gridHat P i w) ∂μ :=
  Measure.measurable_lintegral (continuous_gridHat P i).measurable.ennreal_ofReal

theorem measurable_categoricalProjMeasure : Measurable (categoricalProjMeasure P) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  simp_rw [categoricalProjMeasure_apply]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_lintegral_gridHat P i).mul_const _

/-- **The categorical projection commutes with integrals of measures.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. Let $(A, \mathcal{A})$ be a measurable
space, $m$ a measure on it and $a \mapsto \kappa_a$ a measurable map from $A$ to the measures on the
Borel sets of $\mathbb{R}$. Then

$$\Pi_{\mathcal{C}} \Bigl( \int \kappa_a \, m(da) \Bigr)
  = \int \Pi_{\mathcal{C}} \kappa_a \, m(da),$$

where $\int \kappa_a \, m(da)$ is the measure $B \mapsto \int \kappa_a(B) \, m(da)$ and
$\Pi_{\mathcal{C}}$ the categorical projection of measures (`categoricalProjMeasure`).

In Lean the integral of measures is `m.bind κ`. -/
theorem categoricalProjMeasure_bind {α : Type*} [MeasurableSpace α] (m : Measure α)
    {κ : α → Measure ℝ}
    (hκ : Measurable κ) :
    categoricalProjMeasure P (m.bind κ) = m.bind fun a ↦ categoricalProjMeasure P (κ a) := by
  ext s hs
  have hm : Measurable fun a ↦ categoricalProjMeasure P (κ a)
      := (measurable_categoricalProjMeasure P).comp hκ
  rw [Measure.bind_apply hs hm.aemeasurable, categoricalProjMeasure_apply]
  simp_rw [categoricalProjMeasure_apply]
  have hmeas : ∀ i, Measurable fun a ↦ ∫⁻ w, ENNReal.ofReal (gridHat P i w) ∂(κ a) :=
    fun i ↦ (measurable_lintegral_gridHat P i).comp hκ
  rw [lintegral_finsetSum _ fun i _ ↦ (hmeas i).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_mul_const _ (hmeas i),
    Measure.lintegral_bind hκ.aemeasurable
      (continuous_gridHat P i).measurable.ennreal_ofReal.aemeasurable]

lemma gridHat_eq_zero_of_le {i : Fin (P.n + 1)} (hi : i ≠ 0) {w : ℝ}
    (hw : w ≤ P.points (i.pred hi).castSucc) : gridHat P i w = 0 := by
  have hlt : P.points (i.pred hi).castSucc < P.points i := by
    have := gap_pos P (i.pred hi); rw [Fin.succ_pred] at this; linarith
  rw [gridHat_eq_sub, rightPart_of_le P (hw.trans hlt.le), sub_zero]
  simp only [leftPart, hi, ↓reduceDIte]
  exact ramp_of_le P _ hw

lemma gridHat_eq_zero_of_ge {i : Fin (P.n + 1)} (hi : i ≠ Fin.last P.n) {w : ℝ}
    (hw : P.points (i.castPred hi).succ ≤ w) : gridHat P i w = 0 := by
  have hlt : P.points i < P.points (i.castPred hi).succ := by
    have := gap_pos P (i.castPred hi); rw [Fin.castSucc_castPred] at this; linarith
  rw [gridHat_eq_sub, leftPart_of_lt P (hlt.trans_le hw)]
  simp only [rightPart, hi, ↓reduceDIte]
  rw [ramp_of_ge P _ hw, sub_self]

lemma gridHat_zero_of_le {w : ℝ} (hw : w ≤ P.points 0) : gridHat P 0 w = 1 := by
  rw [gridHat_eq_sub, rightPart_of_le P hw]
  simp [leftPart]

lemma gridHat_last_of_ge {w : ℝ}
    (hw : P.points (Fin.last P.n) ≤ w) : gridHat P (Fin.last P.n) w = 1 := by
  rw [gridHat_eq_sub]
  simp only [rightPart, ↓reduceDIte, sub_zero, leftPart]
  split_ifs with h
  · rfl
  · exact ramp_of_ge P _ (by rw [Fin.succ_pred]; exact hw)

lemma gridHat_castSucc_of_mem (j : Fin P.n) {w : ℝ} (hw₁ : P.points j.castSucc ≤ w)
    (hw₂ : w ≤ P.points j.succ) :
    gridHat P j.castSucc w = (P.points j.succ - w) / (P.points j.succ - P.points j.castSucc) := by
  have hpos := gap_pos P j
  have hl : leftPart P j.castSucc w = 1 := by
    unfold leftPart
    split_ifs with h
    · rfl
    · exact ramp_of_ge P _ (by rw [Fin.succ_pred]; exact hw₁)
  have hr : rightPart P j.castSucc w =
      (w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc) := by
    simp only [rightPart, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]
    exact ramp_of_mem P j hw₁ hw₂
  rw [gridHat_eq_sub, hl, hr]
  field_simp
  ring

lemma gridHat_succ_of_mem (j : Fin P.n) {w : ℝ} (hw₁ : P.points j.castSucc ≤ w)
    (hw₂ : w ≤ P.points j.succ) :
    gridHat P j.succ w = (w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc) := by
  have hl : leftPart P j.succ w =
      (w - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc) := by
    simp only [leftPart, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
    exact ramp_of_mem P j hw₁ hw₂
  rw [gridHat_eq_sub, hl, rightPart_of_le P hw₂, sub_zero]

theorem categoricalProjMeasure_dirac (y : ℝ) :
    categoricalProjMeasure P (Measure.dirac y) = ∑ i, ENNReal.ofReal (gridHat P i y)
      • Measure.dirac (P.points i) := by
  simp [categoricalProjMeasure, lintegral_dirac]

/-- **Categorical projection of a Dirac mass below the grid.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For $y \le z_1$,
$\Pi_{\mathcal{C}} \delta_y = \delta_{z_1}$, with $\Pi_{\mathcal{C}}$ the categorical projection
(`categoricalProjMeasure`).

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, equation (7) (Section 3.3,
p. 5), which gives this case for the equally spaced grid of Section 3.1. The same formula is
proved here for an arbitrary strictly increasing finite grid. -/
theorem categoricalProjMeasure_dirac_of_le_left {y : ℝ} (hy : y ≤ a) :
    categoricalProjMeasure P (Measure.dirac y) = Measure.dirac a := by
  rw [← P.first] at hy
  conv_rhs => rw [← P.first]
  rw [categoricalProjMeasure_dirac, Finset.sum_eq_single 0]
  · rw [gridHat_zero_of_le P hy, ENNReal.ofReal_one, one_smul]
  · intro i _ hi
    rw [gridHat_eq_zero_of_le P hi (hy.trans (P.ordered.monotone (Fin.zero_le _))),
      ENNReal.ofReal_zero, zero_smul]
  · simp

/-- **Categorical projection of a Dirac mass above the grid.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For $y > z_K$,
$\Pi_{\mathcal{C}} \delta_y = \delta_{z_K}$, with $\Pi_{\mathcal{C}}$ the categorical projection
(`categoricalProjMeasure`).

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, equation (7) (Section 3.3,
p. 5), which gives this case for the equally spaced grid of Section 3.1. The same formula is
proved here for an arbitrary strictly increasing finite grid. -/
theorem categoricalProjMeasure_dirac_of_right_lt {y : ℝ} (hy : b < y) :
    categoricalProjMeasure P (Measure.dirac y) = Measure.dirac b := by
  rw [← P.last] at hy
  conv_rhs => rw [← P.last]
  rw [categoricalProjMeasure_dirac, Finset.sum_eq_single (Fin.last P.n)]
  · rw [gridHat_last_of_ge P hy.le, ENNReal.ofReal_one, one_smul]
  · intro i _ hi
    rw [gridHat_eq_zero_of_ge P hi ((P.ordered.monotone (Fin.le_last _)).trans hy.le),
      ENNReal.ofReal_zero, zero_smul]
  · simp

/-- **Categorical projection of a Dirac mass inside the grid.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For $1 \le i < K$ and
$z_i < y \le z_{i+1}$,

$$\Pi_{\mathcal{C}} \delta_y = \frac{z_{i+1} - y}{z_{i+1} - z_i} \delta_{z_i}
  + \frac{y - z_i}{z_{i+1} - z_i} \delta_{z_{i+1}},$$

with $\Pi_{\mathcal{C}}$ the categorical projection (`categoricalProjMeasure`).

In Lean the points are `P.points j.castSucc` and `P.points j.succ` for `j : Fin P.n`.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, equation (7) (Section 3.3,
p. 5), which gives this case for the equally spaced grid of Section 3.1. The same formula is
proved here for an arbitrary strictly increasing finite grid. -/
theorem categoricalProjMeasure_dirac_of_mem_Ioc (j : Fin P.n)
    {y : ℝ} (hy₁ : P.points j.castSucc < y)
    (hy₂ : y ≤ P.points j.succ) :
    categoricalProjMeasure P (Measure.dirac y) =
      ENNReal.ofReal ((P.points j.succ - y) / (P.points j.succ - P.points j.castSucc)) •
          Measure.dirac (P.points j.castSucc) +
        ENNReal.ofReal ((y - P.points j.castSucc) / (P.points j.succ - P.points j.castSucc)) •
          Measure.dirac (P.points j.succ) := by
  rw [categoricalProjMeasure_dirac, Finset.sum_eq_add j.castSucc j.succ (Fin.castSucc_lt_succ).ne]
  · rw [gridHat_castSucc_of_mem P j hy₁.le hy₂, gridHat_succ_of_mem P j hy₁.le hy₂]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi.1 with h | h
    · have hne : i ≠ Fin.last P.n := (h.trans (Fin.castSucc_lt_last j)).ne
      have hle : (i.castPred hne).succ ≤ j.castSucc := by
        rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.coe_castPred, Fin.val_castSucc]
        exact h
      rw [gridHat_eq_zero_of_ge P hne ((P.ordered.monotone hle).trans hy₁.le),
        ENNReal.ofReal_zero, zero_smul]
    · have h' : j.succ < i := by
        rcases lt_or_gt_of_ne hi.2 with h'' | h''
        · exfalso
          rw [Fin.lt_def] at h h''; simp at h h''; omega
        · exact h''
      have hne : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) h').ne'
      have hle : j.succ ≤ (i.pred hne).castSucc := by
        rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred]
        rw [Fin.lt_def, Fin.val_succ] at h'; omega
      rw [gridHat_eq_zero_of_le P hne (hy₂.trans (P.ordered.monotone hle)),
        ENNReal.ofReal_zero, zero_smul]
  · simp
  · simp

/-! ### The distribution function of a projection -/

/- The hat functions indexed by `ℕ`, `0` past the last point. -/
private noncomputable def hatN (m : ℕ) (w : ℝ) : ℝ :=
    if h : m < P.n + 1 then gridHat P ⟨m, h⟩ w else 0

private lemma sum_hatN_range (k : ℕ) (hk : k < P.n) (w : ℝ) :
    ∑ m ∈ Finset.range (k + 1), hatN P m w = 1 - ramp P ⟨k, hk⟩ w := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, hatN, Nat.zero_lt_succ,
      ↓reduceDIte, Fin.zero_eta]
    rw [gridHat_eq_sub]
    have hne : (0 : Fin (P.n + 1)) ≠ Fin.last P.n := by
      rw [Ne, Fin.ext_iff]; simp; omega
    simp only [leftPart, ↓reduceDIte, rightPart, hne]
    congr 2
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    simp only [hatN, show k + 1 < P.n + 1 by omega, ↓reduceDIte]
    rw [gridHat_eq_sub]
    have h0 : (⟨k + 1, by omega⟩ : Fin (P.n + 1)) ≠ 0 := by
      rw [Ne, Fin.ext_iff]; simp
    have hl : (⟨k + 1, by omega⟩ : Fin (P.n + 1)) ≠ Fin.last P.n := by
      rw [Ne, Fin.ext_iff]; simp; omega
    simp only [leftPart, h0, ↓reduceDIte, rightPart, hl]
    have e1 : (Fin.pred ⟨k + 1, by omega⟩ h0 : Fin P.n) = ⟨k, by omega⟩ := by
      ext; simp
    have e2 : (Fin.castPred ⟨k + 1, by omega⟩ hl : Fin P.n) = ⟨k + 1, hk⟩ := by
      ext; simp
    rw [e1, e2]
    ring

private lemma sum_gridHat_filter_le (j : Fin P.n) (w : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (P.n + 1) ↦ (i : ℕ) ≤ j), gridHat P i w =
      1 - ramp P j w := by
  rw [Finset.sum_filter]
  have : ∀ i : Fin (P.n + 1), (if (i : ℕ) ≤ (j : ℕ) then gridHat P i w else 0) =
      (fun m : ℕ ↦ if m ≤ (j : ℕ) then hatN P m w else 0) i := by
    intro i
    simp only [hatN, i.isLt, ↓reduceDIte, Fin.eta]
  simp_rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m ≤ (j : ℕ) then hatN P m w else 0), ←
  Finset.sum_filter]
  have hr : (Finset.range (P.n + 1)).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext m; simp; omega
  rw [hr, sum_hatN_range P j j.isLt]

lemma integrable_gridHat (μ : Measure ℝ) [IsFiniteMeasure μ] (i : Fin (P.n + 1)) :
    Integrable (gridHat P i) μ := by
  refine Integrable.of_bound (continuous_gridHat P i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gridHat_nonneg P i w)]
  exact gridHat_le_one P i w

private lemma integral_gridHat_nonneg (μ : Measure ℝ) (i : Fin (P.n + 1)) :
    0 ≤ ∫ w, gridHat P i w ∂μ :=
  integral_nonneg (gridHat_nonneg P i)

lemma cdf_categoricalProj (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ProbabilityTheory.cdf (categoricalProj P ν : Measure ℝ) t =
      ∑ i, if P.points i ≤ t then ∫ w, gridHat P i w ∂(ν : Measure ℝ) else 0 := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, categoricalProj_eq_sum_integral]
  rw [sum_apply]
  simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by simp [indicator]; split_ifs <;> simp))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : P.points i ≤ t
  · simp [h, indicator, ENNReal.toReal_ofReal (integral_gridHat_nonneg P _ i)]
  · simp [h, indicator]

lemma integral_sum_gridHat (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∑ i, ∫ w, gridHat P i w ∂μ = 1 := by
  rw [← integral_finsetSum _ fun i _ ↦ integrable_gridHat P μ i]
  simp [sum_gridHat]

private lemma volume_Ioc_inter_Iio (a b w : ℝ) :
    volume (Ioc a b ∩ Iio w) = ENNReal.ofReal (min b w - a) := by
  apply le_antisymm
  · calc volume (Ioc a b ∩ Iio w) ≤ volume (Ioc a (min b w)) :=
          measure_mono fun s hs ↦ ⟨hs.1.1, le_min hs.1.2 (le_of_lt hs.2)⟩
      _ = _ := Real.volume_Ioc
  · calc ENNReal.ofReal (min b w - a) = volume (Ioo a (min b w)) := Real.volume_Ioo.symm
      _ ≤ _ := measure_mono fun s (hs : s ∈ Ioo a (min b w)) ↦
          (⟨⟨hs.1, (hs.2.trans_le (min_le_left _ _)).le⟩, hs.2.trans_le (min_le_right _ _)⟩ :
            s ∈ Ioc a b ∩ Iio w)

private lemma ramp_eq_integral (j : Fin P.n) (w : ℝ) :
    ramp P j w = (P.points j.succ - P.points j.castSucc)⁻¹ *
      ∫ s in Ioc (P.points j.castSucc) (P.points j.succ), (Iio w).indicator 1 s := by
  have hab := gap_pos P j
  rw [integral_indicator_one measurableSet_Iio, measureReal_def,
    Measure.restrict_apply measurableSet_Iio, inter_comm, volume_Ioc_inter_Iio,
    ENNReal.toReal_ofReal']
  rcases le_or_gt w (P.points j.castSucc) with h | h
  · rw [ramp_of_le P j h, max_eq_right (by linarith [min_le_right (P.points j.succ) w])]
    simp
  rcases le_or_gt (P.points j.succ) w with h' | h'
  · rw [ramp_of_ge P j h', min_eq_left h', max_eq_left (by linarith)]
    field_simp
  · rw [ramp_of_mem P j h.le h'.le, min_eq_right h'.le, max_eq_left (by linarith)]
    field_simp

private lemma integral_ramp (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : Fin P.n) :
    ∫ w, ramp P j w ∂ν = 1 - (P.points j.succ - P.points j.castSucc)⁻¹ *
      ∫ s in P.points j.castSucc..P.points j.succ, ProbabilityTheory.cdf ν s := by
  have hab := gap_pos P j
  simp_rw [ramp_eq_integral P j]
  rw [integral_const_mul]
  have hint : Integrable (Function.uncurry fun (w s : ℝ) ↦ (Iio w).indicator (1 : ℝ → ℝ) s)
      (ν.prod (volume.restrict (Ioc (P.points j.castSucc) (P.points j.succ)))) := by
    have : (Function.uncurry fun (w s : ℝ) ↦ (Iio w).indicator (1 : ℝ → ℝ) s) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator 1 := by
      ext p; simp [indicator, Function.uncurry]
    rw [this]
    exact (integrable_const 1).indicator (measurableSet_lt measurable_snd measurable_fst)
  rw [integral_integral_swap hint]
  have hin : ∀ s, ∫ w, (Iio w).indicator (1 : ℝ → ℝ) s ∂ν = 1 - ProbabilityTheory.cdf ν s := by
    intro s
    have : (fun w ↦ (Iio w).indicator (1 : ℝ → ℝ) s) = (Ioi s).indicator 1 := by
      ext w; simp [indicator]
    rw [this, integral_indicator_one measurableSet_Ioi, ProbabilityTheory.cdf_eq_real,
      ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  simp_rw [hin]
  have hcdf : Integrable (fun s ↦ ProbabilityTheory.cdf ν s)
      (volume.restrict (Ioc (P.points j.castSucc) (P.points j.succ))) := by
    refine Integrable.of_bound (ProbabilityTheory.cdf ν).mono.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ProbabilityTheory.cdf_nonneg ν s)]
    exact ProbabilityTheory.cdf_le_one ν s
  have hle : P.points j.castSucc ≤ P.points j.succ := (sub_pos.1 hab).le
  rw [intervalIntegral.integral_of_le hle, integral_sub (integrable_const 1) hcdf]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioc_of_le hle, smul_eq_mul, mul_one]
  field_simp

/-- **Distribution function of a categorical projection below the grid.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For every Borel probability measure
$\nu$ on $\mathbb{R}$ and every $t < z_1$, the distribution function of the categorical projection
(`categoricalProj`) satisfies $F_{\Pi_{\mathcal{C}} \nu}(t) = 0$.

In Lean the distribution function is `ProbabilityTheory.cdf`. -/
theorem cdf_categoricalProj_of_lt_left (ν : ProbabilityMeasure ℝ) {t : ℝ} (ht : t < a) :
    ProbabilityTheory.cdf (categoricalProj P ν : Measure ℝ) t = 0 := by
  rw [← P.first] at ht
  rw [cdf_categoricalProj]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [not_le.2 (ht.trans_le (P.ordered.monotone (Fin.zero_le i)))]

/-- **Distribution function of a categorical projection above the grid.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For every Borel probability measure
$\nu$ on $\mathbb{R}$ and every $t \ge z_K$, the distribution function of the categorical projection
(`categoricalProj`) satisfies $F_{\Pi_{\mathcal{C}} \nu}(t) = 1$.

In Lean the distribution function is `ProbabilityTheory.cdf`.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Proposition 6 (p. 10),
which states "$F_{\Pi_{\mathcal{C}} \nu}(z_K) = 1$"; the case $t > z_K$ is derived here. -/
theorem cdf_categoricalProj_of_right_le (ν : ProbabilityMeasure ℝ) {t : ℝ} (ht : b ≤ t) :
    ProbabilityTheory.cdf (categoricalProj P ν : Measure ℝ) t = 1 := by
  rw [← P.last] at ht
  rw [cdf_categoricalProj]
  simp only [(P.ordered.monotone (Fin.le_last _)).trans ht, ↓reduceIte]
  exact integral_sum_gridHat P _

/-- **Distribution function of a categorical projection inside the grid.** Fix a grid
$a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For every Borel probability measure
$\nu$ on $\mathbb{R}$, every $1 \le i < K$ and every $z_i \le t < z_{i+1}$, the distribution
function of the categorical projection (`categoricalProj`) is the average of $F_\nu$ over
$[z_i, z_{i+1}]$:

$$F_{\Pi_{\mathcal{C}} \nu}(t) = \frac{1}{z_{i+1} - z_i} \int_{z_i}^{z_{i+1}} F_\nu(s) \, ds.$$

In Lean the distribution functions are `ProbabilityTheory.cdf`, and the points are
`P.points j.castSucc` and `P.points j.succ` for `j : Fin P.n`.

Source: M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
Distributional Reinforcement Learning*, AISTATS 2018, arXiv:1802.08163v1, Proposition 6 (p. 10),
which states "Further, $F_{\Pi_{\mathcal{C}} \nu}(z_i)$ is equal to the average value of $F_\nu$ in
the interval $[z_i, z_{i+1}]$, for $i = 1, \dots, K - 1$"; the case $z_i < t < z_{i+1}$ is derived
here. -/
theorem cdf_categoricalProj_of_mem_Ico (ν : ProbabilityMeasure ℝ) (j : Fin P.n) {t : ℝ}
    (ht₁ : P.points j.castSucc ≤ t) (ht₂ : t < P.points j.succ) :
    ProbabilityTheory.cdf (categoricalProj P ν : Measure ℝ) t =
      (P.points j.succ - P.points j.castSucc)⁻¹ *
        ∫ s in P.points j.castSucc..P.points j.succ, ProbabilityTheory.cdf (ν : Measure ℝ) s := by
  rw [cdf_categoricalProj]
  have hiff : ∀ i : Fin (P.n + 1), P.points i ≤ t ↔ (i : ℕ) ≤ j := by
    intro i
    constructor
    · intro h
      by_contra hc
      have : j.succ ≤ i := by rw [Fin.le_def, Fin.val_succ]; omega
      exact absurd (ht₂.trans_le (P.ordered.monotone this)) (not_lt.2 h)
    · intro h
      have hij : i ≤ j.castSucc := by rw [Fin.le_def]; simpa using h
      exact (P.ordered.monotone hij).trans ht₁
  simp_rw [hiff]
  rw [← Finset.sum_filter, ← integral_finsetSum _ fun i _ ↦ integrable_gridHat P _ i]
  simp_rw [sum_gridHat_filter_le P j]
  rw [integral_sub (integrable_const 1), integral_const, integral_ramp P]
  · simp
  · refine Integrable.of_bound (continuous_ramp P j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg P j w)]
    exact ramp_le_one P j w

end MathlibExt.Probability.CategoricalProjection
