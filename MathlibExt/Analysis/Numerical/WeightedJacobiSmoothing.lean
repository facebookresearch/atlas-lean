/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.GalerkinCoarseGrid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Jacobi smoothing for the one-dimensional model problem

For the second-difference matrix $K$ of `Matrix.dirichletStencil1D`, the weighted Jacobi iteration
matrix $M_\omega = I - \frac{\omega}{2} K$ has the sine vectors as eigenvectors, with eigenvalues
$\mu_j(\omega) = 1 - \omega + \omega\cos\frac{j\pi}{N+1}$. The smoothest mode is damped by a factor
that tends to $1$ as the grid is refined, while for the weight $\omega = 2/3$ every mode of the
upper half of the spectrum is damped by a factor at most $1/3$ in size. The largest damping factor
over the upper half of the frequencies, $\max(1 - \omega, |1 - 2\omega|)$ for
$\omega \in (0, 1]$, is smallest exactly at $\omega = 2/3$, and plain Jacobi, $\omega = 1$,
damps the highest and the lowest modes by factors of the same size.

## Main results

- `Matrix.dirichletStencil1D_weightedJacobi_smoothing`: the eigenvectors and eigenvalues of
  $M_\omega$, the limit of $\mu_1(\omega)$, the bound $1/3$ for $\omega = 2/3$, the largest value
  of $|1 - \omega + \omega\cos\phi|$ on $[\pi/2, \pi]$, the unique optimal weight, and the
  equal sizes of $\mu_N(1)$ and $\mu_1(1)$.

## Implementation notes

The eigenvector identity $K y_j = (2 - 2\cos\frac{j\pi}{N+1}) y_j$ is a private lemma here: it is
the subject of its own planned page, which this module does not state.

## References

- G. Strang, *Computational Science and Engineering*, draft Section 6.2, "Iterative Methods",
  MIT OpenCourseWare 18.086 (2006), equations (4), (6)–(8) and Figure 6.8.
  <https://ocw.mit.edu/courses/18-086-mathematical-methods-for-engineers-ii-spring-2006/resources/am62/>
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*,
  University of Minnesota, version of 22 March 2018, Chapter 3, Sections 1 and 3.
  <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
-/

open Filter Real Set Topology

namespace Matrix

public section

-- For `Y : ℕ → ℝ` vanishing at `0` and at `N + 1`, the stencil applied to the restriction of `Y`
-- to `1, …, N` is the second difference `2 Y (i + 1) - Y i - Y (i + 2)`.
private lemma dirichletStencil1D_mulVec_apply {N : ℕ} (Y : ℕ → ℝ) (h0 : Y 0 = 0)
    (hN : Y (N + 1) = 0) (i : Fin N) :
    (dirichletStencil1D N *ᵥ fun k : Fin N => Y ((k : ℕ) + 1)) i =
      2 * Y ((i : ℕ) + 1) - Y i - Y ((i : ℕ) + 1 + 1) := by
  obtain ⟨a, ha⟩ := i
  simp only [mulVec, dotProduct, dirichletStencil1D]
  rw [Fin.sum_univ_eq_sum_range (fun m => (if a = m then (2 : ℝ) else
    if a + 1 = m ∨ m + 1 = a then -1 else 0) * Y (m + 1)) N]
  have hsplit : ∀ m, (if a = m then (2 : ℝ) else if a + 1 = m ∨ m + 1 = a then -1 else 0) *
      Y (m + 1) = (if m = a then 2 * Y (a + 1) else 0) - (if m = a + 1 then Y (a + 1 + 1) else 0) -
        (if m + 1 = a then Y a else 0) := by
    intro m
    by_cases h1 : m = a
    · subst h1
      simp
    · by_cases h2 : m = a + 1
      · subst h2
        simp [show a + 1 + 1 ≠ a by omega]
      · by_cases h3 : m + 1 = a
        · subst h3
          simp [show m ≠ m + 1 + 1 by omega]
        · simp [h1, h2, h3, Ne.symm h1, show a + 1 ≠ m by omega]
  rw [Finset.sum_congr rfl fun m _ => hsplit m, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 ha)]
  have h2 : (if a + 1 ∈ Finset.range N then Y (a + 1 + 1) else 0) = Y (a + 1 + 1) := by
    split_ifs with h
    · rfl
    · rw [show a + 1 = N by simp at h; omega, hN]
  have h3 : (∑ m ∈ Finset.range N, if m + 1 = a then Y a else 0) = Y a := by
    cases a with
    | zero => simp [h0]
    | succ b =>
      simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]
  rw [h2, h3]
  ring

-- The sine vectors are eigenvectors of the stencil: `K y_j = (2 - 2 cos (j π / (N + 1))) y_j`.
private lemma dirichletStencil1D_mulVec_sin (N j : ℕ) :
    dirichletStencil1D N *ᵥ (fun i : Fin N => sin (((i : ℕ) + 1) * j * π / (N + 1))) =
      (2 - 2 * cos (j * π / (N + 1))) • fun i : Fin N => sin (((i : ℕ) + 1) * j * π / (N + 1)) := by
  set θ : ℝ := j * π / (N + 1) with hθ
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hy : (fun i : Fin N => sin (((i : ℕ) + 1) * j * π / (N + 1))) =
      fun i : Fin N => (fun m : ℕ => sin (m * θ)) ((i : ℕ) + 1) := by
    funext i
    simp only [hθ]
    push_cast
    ring_nf
  rw [hy]
  funext i
  rw [dirichletStencil1D_mulVec_apply (fun m : ℕ => sin (m * θ)) (by simp) ?_ i]
  · simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    have e₁ : ((i : ℕ) + 1 + 1 : ℝ) * θ = ((i : ℕ) + 1) * θ + θ := by ring
    have e₂ : ((i : ℕ) : ℝ) * θ = ((i : ℕ) + 1) * θ - θ := by ring
    rw [e₁, e₂, sin_add, sin_sub]
    ring
  · simp only [hθ]
    push_cast
    rw [show ((N : ℝ) + 1) * (j * π / (N + 1)) = j * π by field_simp]
    exact sin_nat_mul_pi j

/-- **Weighted Jacobi smoothing for the one-dimensional model problem.** For $N \ge 1$, let $K$
be the $N \times N$ matrix `dirichletStencil1D N`, with $2$ on the diagonal and $-1$ on the two
adjacent diagonals: the second-difference matrix of $-u'' = f$, $u(0) = u(1) = 0$, on $N$ interior
points. For a weight $\omega \in (0, 1]$, the weighted Jacobi iteration
$x \mapsto x + \frac{\omega}{2}(b - Kx)$ has the iteration matrix
$M_\omega = I - \frac{\omega}{2} K$, that is,
$x + \frac{\omega}{2}(b - Kx) = M_\omega x + \frac{\omega}{2} b$. The iteration
$x \mapsto x + \omega D^{-1}(b - Ax)$ for the scaled matrix $A = (N+1)^2 K$, whose diagonal is
$D = 2(N+1)^2 I$, has the same iteration matrix, $I - \frac{\omega}{2(N+1)^2} A = M_\omega$.
Write $\mu_j(w) = 1 - w + w\cos\frac{j\pi}{N+1}$ for a weight $w$ and a natural number $j$, and
$y_j = \bigl(\sin\frac{ij\pi}{N+1}\bigr)_{i=1}^{N}$. Then:

1. for $1 \le j \le N$, the vector $y_j$ is nonzero, $M_\omega y_j = \mu_j(\omega) y_j$, and
   $\mu_j(\omega) = 1 - 2\omega\sin^2\frac{j\pi}{2(N+1)}$;
2. the eigenvalue $1 - 2\omega\sin^2\frac{\pi}{2(n+1)}$ of the smoothest mode for $n$ interior
   points tends to $1$ as $n \to \infty$;
3. $|\mu_j(2/3)| \le \frac{1}{3}$ for every $j$ with $\frac{N+1}{2} \le j \le N$; the largest value
   of $|1 - \omega + \omega\cos\phi|$ for $\frac{\pi}{2} \le \phi \le \pi$ is
   $\max(1 - \omega, |1 - 2\omega|)$; and this bound equals $\frac{1}{3}$ at the weight $2/3$ and
   exceeds $\frac{1}{3}$ at every other weight in $(0, 1]$;
4. for plain Jacobi, $\omega = 1$, the eigenvalues are $\mu_j(1) = \cos\frac{j\pi}{N+1}$, and
   $|\mu_N(1)| = |\mu_1(1)|$.

The hypothesis $N \ge 1$ is kept as the setting of the model problem; the conclusions hold for
$N = 0$ as well.

Source: derived here, for the weighted Jacobi smoothing analysis in G. Strang,
*Computational Science and Engineering*, draft Section 6.2, "Iterative Methods", MIT
OpenCourseWare 18.086 (2006), which is stated there for $K$ and $\theta = \pi/(N+1)$: the Jacobi
iteration matrix $I - \frac{1}{2} K$ in (4), its eigenvalues $\cos j\theta$ in (6), with the same
size at $j = 1$ and $j = N$, the weighted Jacobi eigenvalues $1 - \omega + \omega\cos j\theta$ in
(8), and the weight $2/3$ as the best one for damping the modes with $j\theta$ between
$\frac{\pi}{2}$ and $\pi$ by at least $\frac{1}{3}$, from the values at
$j\theta = \frac{\pi}{2}$ and $j\theta = \pi$, any other weight making one of them larger in
size (Figure 6.8). The eigenvectors, the scaled matrix, the limit for the smoothest mode and the
largest value over $[\frac{\pi}{2}, \pi]$ for every weight in $(0, 1]$ are derived here.

Source: D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*,
University of Minnesota, version of 22 March 2018, Chapter 3, which states in Section 1 the damped
iteration $u \mapsto u + \alpha B(f - Au)$, with Jacobi's $B = D^{-1}$ and damping for
$0 < \alpha < 1$, and in Section 3 that damped Jacobi smooths the error of the one-dimensional
discrete Laplacian while undamped Jacobi converges slowly on its highest modes as well as on its
lowest. -/
theorem dirichletStencil1D_weightedJacobi_smoothing (N : ℕ) (_hN : 1 ≤ N) (ω : ℝ)
    (hω : ω ∈ Ioc (0 : ℝ) 1) :
    let K := dirichletStencil1D N
    let M : Matrix (Fin N) (Fin N) ℝ := 1 - (ω / 2) • K
    let μ : ℝ → ℕ → ℝ := fun w j => 1 - w + w * cos (j * π / (N + 1))
    let y : ℕ → Fin N → ℝ := fun j i => sin (((i : ℕ) + 1) * j * π / (N + 1))
    (∀ b x : Fin N → ℝ, x + (ω / 2) • (b - K *ᵥ x) = M *ᵥ x + (ω / 2) • b) ∧
    1 - (ω / (2 * (N + 1) ^ 2)) • dirichletMatrix1D N (1 / (N + 1)) = M ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ N →
      y j ≠ 0 ∧ M *ᵥ y j = μ ω j • y j ∧
        μ ω j = 1 - 2 * ω * sin (j * π / (2 * (N + 1))) ^ 2) ∧
    Tendsto (fun n : ℕ => 1 - 2 * ω * sin (π / (2 * (n + 1))) ^ 2) atTop (𝓝 1) ∧
    (∀ j : ℕ, (N + 1 : ℝ) / 2 ≤ j → j ≤ N → |μ (2 / 3) j| ≤ 1 / 3) ∧
    IsGreatest ((fun φ => |1 - ω + ω * cos φ|) '' Icc (π / 2) π) (max (1 - ω) |1 - 2 * ω|) ∧
    max (1 - 2 / 3) |1 - 2 * (2 / 3)| = (1 / 3 : ℝ) ∧
    (∀ w ∈ Ioc (0 : ℝ) 1, w ≠ 2 / 3 → 1 / 3 < max (1 - w) |1 - 2 * w|) ∧
    (∀ j : ℕ, μ 1 j = cos (j * π / (N + 1))) ∧ |μ 1 N| = |μ 1 1| := by
  intro K M μ y
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  refine ⟨fun b x => ?_, ?_, fun j hj hjN => ⟨?_, ?_, ?_⟩, ?_, fun j hj hjN => ?_, ⟨?_, ?_⟩, ?_,
    fun w hw hw' => ?_, fun j => ?_, ?_⟩
  · -- the iteration matrix
    simp only [M, sub_mulVec, one_mulVec, smul_mulVec, smul_sub]
    abel
  · -- the scaled matrix
    simp only [M, dirichletMatrix1D, smul_smul, K]
    congr 2
    field_simp
  · -- `y j ≠ 0`, from its first entry
    intro h
    have h0 := congr_fun h ⟨0, by omega⟩
    simp only [y, Nat.cast_zero, zero_add, one_mul, Pi.zero_apply] at h0
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne' h0
    rw [div_lt_iff₀ hN1]
    have : (j : ℝ) ≤ N := by exact_mod_cast hjN
    nlinarith [pi_pos]
  · -- the eigenvalue equation
    simp only [M, μ, y, K, sub_mulVec, one_mulVec, smul_mulVec, dirichletStencil1D_mulVec_sin]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · -- the half-angle form of `μ_j(ω)`
    simp only [μ]
    have h := cos_sq (j * π / (2 * (N + 1)))
    rw [sin_sq, h, show 2 * (j * π / (2 * (N + 1))) = j * π / (N + 1) by field_simp]
    ring
  · -- the smoothest mode
    have hc : Continuous fun x : ℝ => 1 - 2 * ω * sin (π / 2 * x) ^ 2 := by fun_prop
    convert (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
    · funext n
      simp only [Function.comp]
      congr 3
      field_simp
    · simp
  · -- the weight `2 / 3` on the upper half of the modes
    have hφ1 : π / 2 ≤ j * π / (N + 1) := by
      rw [le_div_iff₀ hN1]
      nlinarith [pi_pos]
    have hφ2 : j * π / (N + 1) ≤ π := by
      rw [div_le_iff₀ hN1]
      have : (j : ℝ) ≤ N := by exact_mod_cast hjN
      nlinarith [pi_pos]
    have hcos : cos (j * π / (N + 1)) ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le hφ1 (by linarith [pi_pos])
    have hcos' := neg_one_le_cos (j * π / (N + 1))
    simp only [μ]
    rw [abs_le]
    constructor <;> linarith
  · -- the largest value is attained, at `π / 2` or at `π`
    rcases le_total (1 - ω) |1 - 2 * ω| with h | h
    · refine ⟨π, ⟨by linarith [pi_pos], le_rfl⟩, ?_⟩
      simp only [cos_pi, max_eq_right h]
      ring_nf
    · refine ⟨π / 2, ⟨le_rfl, by linarith [pi_pos]⟩, ?_⟩
      simp only [cos_pi_div_two, mul_zero, add_zero, max_eq_left h]
      exact abs_of_nonneg (by linarith [hω.2])
  · -- and it bounds every value
    rintro _ ⟨φ, ⟨hφ1, hφ2⟩, rfl⟩
    have hcos : cos φ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hφ1 (by linarith [pi_pos])
    have h1 : ω * cos φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hω.1.le hcos
    have h2 : -ω ≤ ω * cos φ := by nlinarith [neg_one_le_cos φ, hω.1]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (1 - 2 * ω), le_max_right (1 - ω) |1 - 2 * ω|]
    · linarith [le_max_left (1 - ω) |1 - 2 * ω|]
  · -- the bound at `2 / 3`
    rw [show (1 : ℝ) - 2 * (2 / 3) = -(1 / 3) by norm_num, abs_neg]
    norm_num
  · -- and at any other weight
    rcases lt_or_gt_of_ne hw' with h | h
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith [neg_le_abs (1 - 2 * w)]) (le_max_right _ _)
  · -- plain Jacobi
    simp only [μ]
    ring
  · simp only [μ]
    rw [show (N : ℝ) * π / (N + 1) = π - π / (N + 1) by field_simp; ring, cos_pi_sub]
    simp

end

end Matrix
