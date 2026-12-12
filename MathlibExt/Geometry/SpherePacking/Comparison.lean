/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SpherePacking.LinearProgrammingBound
public import MathlibExt.Geometry.Spherical.CohnElkiesLinearProgram
public import MathlibExt.Geometry.Spherical.KeplerPackingComparison

/-!
# Optimal sphere packings from the Cohn–Elkies bound

A packing whose density reaches an upper bound on the sphere-packing constant determines that
constant. Combined with the Cohn–Elkies linear programming bound
(`MathlibExt.Geometry.SpherePacking.euclideanPackingDensity_le_cohnElkies`), a packing of density
`f 0 / 𝓕 f 0 · vol(ball 0 (1 / 2))`, for a Cohn–Elkies function `f`, is optimal, and the optimal
density `MathlibExt.Geometry.KeplerPackingComparison.Δ d` (the supremum over packings of open unit
balls) equals it (`optimalDensity_eq_of_linearProgrammingBound`). The Cohn–Elkies functions are the
admissible functions `MathlibExt.Geometry.PackingBounds.FullAdmissible` of the full linear
program.

The packings, densities and packing constant are those of
`MathlibExt.Geometry.Spherical.EuclideanPackingDensity`, which
`MathlibExt.Geometry.KeplerPackingComparison.optimalDensity_eq_toReal` relates to `Δ`.

We also show that the optimal density is at most the value
`MathlibExt.Geometry.PackingBounds.fullLinearProgram d` of the full Cohn–Elkies linear program in
every positive dimension (`optimalDensity_le_fullLinearProgram`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal FourierTransform SchwartzMap

namespace MathlibExt.Geometry.SpherePacking

open KeplerPackingComparison (Δ)

variable {d : ℕ}

/-- **A packing reaching an upper bound is optimal.** Let $d \in \mathbb{N}$, let
$\delta \in [0, \infty]$ and let $P$ be a Euclidean packing in $\mathbb{R}^d$. If the sphere-packing
constant $\rho_d \in [0, \infty]$ of $\mathbb{R}^d$ (`euclideanPackingDensity d`, the supremum of
the upper densities of the Euclidean packings in $\mathbb{R}^d$) is at most $\delta$ and the upper
density of $P$ is at least $\delta$, then $\rho_d = \delta$. -/
theorem euclideanPackingDensity_eq_of_le_upperDensity (P : EuclideanPacking d) {δ : ℝ≥0∞}
    (hle : euclideanPackingDensity d ≤ δ) (hP : δ ≤ P.upperDensity) :
    euclideanPackingDensity d = δ :=
  le_antisymm hle (hP.trans P.upperDensity_le_euclideanPackingDensity)

/-- **The optimal density from a packing reaching an upper bound.** Let $d \in \mathbb{N}$, let
$\delta \in [0, \infty]$ and let $P$ be a Euclidean packing in $\mathbb{R}^d$. If the sphere-packing
constant $\rho_d \in [0, \infty]$ of $\mathbb{R}^d$ (`euclideanPackingDensity d`, the supremum of
the upper densities of the Euclidean packings in $\mathbb{R}^d$) is at most $\delta$ and the upper
density of $P$ is at least $\delta$, then the optimal density $\Delta(d)$ of packings of open unit
balls in $\mathbb{R}^d$ (`KeplerPackingComparison.Δ d`) is the real number $\delta$ when
$\delta < \infty$, and $0$ when $\delta = \infty$. -/
theorem optimalDensity_eq_toReal_of_le_upperDensity (P : EuclideanPacking d) {δ : ℝ≥0∞}
    (hle : euclideanPackingDensity d ≤ δ) (hP : δ ≤ P.upperDensity) : Δ d = δ.toReal := by
  rw [KeplerPackingComparison.optimalDensity_eq_toReal,
    euclideanPackingDensity_eq_of_le_upperDensity P hle hP]

/-- **The optimal density from a packing of known real density.** Let $d \in \mathbb{N}$, let
$\delta \ge 0$ be real and let $P$ be a Euclidean packing in $\mathbb{R}^d$ with upper density
$\delta$. If the sphere-packing constant $\rho_d \in [0, \infty]$ of $\mathbb{R}^d$
(`euclideanPackingDensity d`, the supremum of the upper densities of the Euclidean packings in
$\mathbb{R}^d$) is at most $\delta$, then the optimal density $\Delta(d)$ of packings of open unit
balls in $\mathbb{R}^d$ (`KeplerPackingComparison.Δ d`) equals $\delta$. -/
theorem optimalDensity_eq_of_upperDensity_eq (P : EuclideanPacking d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hP : P.upperDensity = ENNReal.ofReal δ)
    (hle : euclideanPackingDensity d ≤ ENNReal.ofReal δ) : Δ d = δ := by
  rw [optimalDensity_eq_toReal_of_le_upperDensity P hle hP.ge, ENNReal.toReal_ofReal hδ]

section LinearProgramming

open PackingBounds

/-- The quotient `g 0 / 𝓕 g 0` of an admissible function `g` of the full Cohn–Elkies linear program
is nonnegative. -/
private lemma fullQuotient_nonneg (g : FullAdmissible d) : 0 ≤ fullQuotient g := by
  rw [fullQuotient]
  exact div_nonneg ((norm_nonneg _).trans (g.norm_function_le_re_function_zero 0))
    g.fourier_zero_pos.le

/-- **The Cohn–Elkies bound with a real right-hand side.** Let $d \ge 1$ and let $g$ be an
admissible function of the full Cohn–Elkies linear program (`PackingBounds.FullAdmissible d`: a
Schwartz function $g : \mathbb{R}^d \to \mathbb{C}$ such that $g$ and its Fourier transform
$\hat g(\xi) = \int_{\mathbb{R}^d} g(x)\, e^{-2\pi i \langle x, \xi \rangle}\,dx$ take only real
values, $\hat g(\xi) \ge 0$ for every $\xi$, $\hat g(0) > 0$, and $g(x) \le 0$ whenever
$\lVert x \rVert \ge 1$). Then the sphere-packing constant $\rho_d \in [0, \infty]$ of
$\mathbb{R}^d$ (`euclideanPackingDensity d`, the supremum of the upper densities of the Euclidean
packings in $\mathbb{R}^d$) satisfies

$$
\rho_d \le \frac{g(0)}{\hat g(0)} \operatorname{vol}\big(B(0, 1/2)\big),
$$

where $B(0, 1/2)$ is the open ball of radius $1/2$ about the origin and $\operatorname{vol}$ is
Lebesgue measure. -/
theorem euclideanPackingDensity_le_ofReal_of_linearProgramming (hd : 0 < d)
    (g : FullAdmissible d) :
    euclideanPackingDensity d ≤ ENNReal.ofReal (fullQuotient g *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) := by
  have hReal : ∀ x, ↑(g.function x).re = g.function x := fun x ↦
    Complex.ext rfl (by simp [g.real x])
  have hRealFourier : ∀ x, ↑(𝓕 g.function x).re = 𝓕 g.function x := fun x ↦
    Complex.ext rfl (by simp [g.fourier_real x])
  have hne : g.function ≠ 0 := fun h ↦ by
    have := g.fourier_zero_pos
    simp [h] at this
  have h := euclideanPackingDensity_le_cohnElkies hne hReal hRealFourier g.outside_nonpos
    g.fourier_nonneg hd
  rw [← SchwartzMap.fourier_coe] at h
  rwa [fullQuotient, ENNReal.ofReal_mul' measureReal_nonneg,
    ENNReal.ofReal_div_of_pos g.fourier_zero_pos, measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- **Optimality from the Cohn–Elkies bound.** Let $d \ge 1$, let $g$ be an admissible function of
the full Cohn–Elkies linear program (`PackingBounds.FullAdmissible d`: a Schwartz function
$g : \mathbb{R}^d \to \mathbb{C}$ such that $g$ and its Fourier transform
$\hat g(\xi) = \int_{\mathbb{R}^d} g(x)\, e^{-2\pi i \langle x, \xi \rangle}\,dx$ take only real
values, $\hat g(\xi) \ge 0$ for every $\xi$, $\hat g(0) > 0$, and $g(x) \le 0$ whenever
$\lVert x \rVert \ge 1$), and let $P$ be a Euclidean packing in $\mathbb{R}^d$ whose upper density
is the real number $\delta = \frac{g(0)}{\hat g(0)} \operatorname{vol}(B(0, 1/2))$, where
$B(0, 1/2)$ is the open ball of radius $1/2$ about the origin and $\operatorname{vol}$ is Lebesgue
measure. Then the optimal density $\Delta(d)$ of packings of open unit balls in $\mathbb{R}^d$
(`KeplerPackingComparison.Δ d`) equals $\delta$. -/
theorem optimalDensity_eq_of_linearProgrammingBound (hd : 0 < d) (g : FullAdmissible d)
    (P : EuclideanPacking d) {δ : ℝ}
    (hδ : fullQuotient g * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) = δ)
    (hP : P.upperDensity = ENNReal.ofReal δ) : Δ d = δ := by
  have hle := euclideanPackingDensity_le_ofReal_of_linearProgramming hd g
  rw [hδ] at hle
  have hδ0 : 0 ≤ δ := hδ ▸ mul_nonneg (fullQuotient_nonneg g) measureReal_nonneg
  exact optimalDensity_eq_of_upperDensity_eq P hδ0 hP hle

end LinearProgramming

section FullLinearProgram

open MathlibExt.Geometry.PackingBounds MathlibExt.Geometry.CohnElkies in
/-- **The optimal density is at most the full Cohn–Elkies linear program.** For every $d > 0$, the
optimal density $\Delta(d)$ of packings of open unit balls in $\mathbb{R}^d$
(`KeplerPackingComparison.Δ d`) satisfies $\Delta(d) \le F(d)$, where $F(d)$ (`fullLinearProgram d`)
is

$$
F(d) = \frac{V_d}{2^d} \inf_g \frac{g(0)}{\hat g(0)},
$$

the infimum in $\mathbb{R}$ runs over the admissible functions $g$ of the full Cohn–Elkies linear
program (`PackingBounds.FullAdmissible d`), $\hat g$ is the Fourier transform of $g$, and $V_d$ is
the volume of the unit ball of $\mathbb{R}^d$. -/
theorem optimalDensity_le_fullLinearProgram (hd : 0 < d) : Δ d ≤ fullLinearProgram d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  have hV : 0 < unitBallVolume d / 2 ^ d := by unfold unitBallVolume; positivity
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      unitBallVolume d / 2 ^ d := by
    rw [measureReal_def, Measure.addHaar_ball _ _ (by norm_num), finrank_euclideanSpace,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← measureReal_def, volume_real_ball_eq_unitBallVolume, one_div, inv_pow, div_eq_mul_inv,
      mul_comm]
  have key : ∀ q ∈ fullQuotientSet d, Δ d / (unitBallVolume d / 2 ^ d) ≤ q := by
    rintro _ ⟨g, rfl⟩
    rw [div_le_iff₀ hV, ← hvol]
    have hle := euclideanPackingDensity_le_ofReal_of_linearProgramming hd g
    rw [KeplerPackingComparison.optimalDensity_eq_toReal]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (fullQuotient_nonneg g) measureReal_nonneg) hle
  have := le_csInf (fullQuotientSet_nonempty d) key
  rw [div_le_iff₀ hV] at this
  rw [fullLinearProgram]
  linarith

end FullLinearProgram

end MathlibExt.Geometry.SpherePacking
