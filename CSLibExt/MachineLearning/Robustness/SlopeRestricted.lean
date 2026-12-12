/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DepthSeparationConstruction
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Slope-restricted activation functions and the quadratic sector condition -/

@[expose] public section

namespace Cslib.MachineLearning.Robustness

open Matrix

/-- **Slope-restricted function.** For real $0 \le \alpha \le \beta$, a function
$\phi : \mathbb{R} \to \mathbb{R}$ is slope-restricted on $[\alpha, \beta]$ if every difference
quotient lies in $[\alpha, \beta]$: for all real $x \ne y$,
$\alpha \le (\phi(x) - \phi(y))/(x - y) \le \beta$. The bound proofs `_hα` and `_hαβ` fix the
interval's domain; the difference-quotient test does not inspect them.

Source: M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas, *Efficient and accurate
estimation of Lipschitz constants for deep neural networks*, NeurIPS 2019, §2.2, Definition 1,
p. 3,
<https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html>.
The source takes $0 \le \alpha < \beta < \infty$ and writes the quotient for all $x, y$; the
page allows $\alpha = \beta$ and asks for distinct $x, y$. -/
def SlopeRestricted (α β : ℝ) (_hα : 0 ≤ α) (_hαβ : α ≤ β) (φ : ℝ → ℝ) : Prop :=
  ∀ x y, x ≠ y → α ≤ (φ x - φ y) / (x - y) ∧ (φ x - φ y) / (x - y) ≤ β

/-- **Quadratic sector condition.** For real $0 \le \alpha \le \beta$, a function
$\phi : \mathbb{R} \to \mathbb{R}$ is slope-restricted on $[\alpha, \beta]$ if and only if
$(\phi(x) - \phi(y) - \alpha(x - y))(\beta(x - y) - (\phi(x) - \phi(y))) \ge 0$ for all real
$x$ and $y$, the case $x = y$ included. The proof of $0 \le \alpha$ specifies the
predicate's domain; the algebraic equivalence of the two inequalities uses only $\alpha \le \beta$.

Source: Fazlyab et al., NeurIPS 2019, §2.2, Eqs. (6)–(7), p. 4, which write the slope condition
as $((\phi(y) - \phi(x))/(y - x) - \alpha)((\phi(y) - \phi(x))/(y - x) - \beta) \le 0$ and, after
multiplying through by $(y - x)^2$, as the quadratic form of `slopeRestricted_iff_quadraticForm`.
The product form, with the case $x = y$, is derived here. -/
theorem slopeRestricted_iff_sector {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {φ : ℝ → ℝ} :
    SlopeRestricted α β hα hαβ φ ↔
      ∀ x y, 0 ≤ (φ x - φ y - α * (x - y)) * (β * (x - y) - (φ x - φ y)) := by
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    obtain ⟨hlo, hhi⟩ := h x y hxy
    set q := (φ x - φ y) / (x - y)
    have hΔ : φ x - φ y = q * (x - y) := (div_mul_cancel₀ _ hd).symm
    rw [hΔ]
    have : (q * (x - y) - α * (x - y)) * (β * (x - y) - q * (x - y)) =
        (x - y) ^ 2 * ((q - α) * (β - q)) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
  · intro h x y hxy
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hd2 : 0 < (x - y) ^ 2 := by positivity
    set q := (φ x - φ y) / (x - y)
    have hΔ : φ x - φ y = q * (x - y) := (div_mul_cancel₀ _ hd).symm
    have hprod := h x y
    rw [hΔ] at hprod
    have hq : 0 ≤ (q - α) * (β - q) := by
      have : (q * (x - y) - α * (x - y)) * (β * (x - y) - q * (x - y)) =
          (x - y) ^ 2 * ((q - α) * (β - q)) := by ring
      rw [this] at hprod
      exact nonneg_of_mul_nonneg_right (by linarith) hd2
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      nlinarith
    · by_contra hlt
      rw [not_le] at hlt
      nlinarith

/-- **Matrix form of the sector condition.** For real $0 \le \alpha \le \beta$, a function
$\phi : \mathbb{R} \to \mathbb{R}$ is slope-restricted on $[\alpha, \beta]$ if and only if, for all
real $x$ and $y$, with $v = (x - y, \phi(x) - \phi(y))$,

$$
v^\top \begin{bmatrix} -2\alpha\beta & \alpha + \beta \\
\alpha + \beta & -2 \end{bmatrix} v \ge 0.
$$

The proof of $0 \le \alpha$ specifies the predicate's domain; the algebraic equivalence of the
two inequalities uses only $\alpha \le \beta$.

Source: Fazlyab et al., NeurIPS 2019, §2.2, Eq. (7), p. 4, obtained there from the quotient form
for $x \ne y$; the case $x = y$, where $v = 0$, is derived here. -/
theorem slopeRestricted_iff_quadraticForm {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    {φ : ℝ → ℝ} :
    SlopeRestricted α β hα hαβ φ ↔ ∀ x y,
      0 ≤ ![x - y, φ x - φ y] ⬝ᵥ
        (!![-2 * α * β, α + β; α + β, -2] *ᵥ ![x - y, φ x - φ y]) := by
  rw [slopeRestricted_iff_sector hα hαβ]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  have h : ![x - y, φ x - φ y] ⬝ᵥ (!![-2 * α * β, α + β; α + β, -2] *ᵥ ![x - y, φ x - φ y]) =
      2 * ((φ x - φ y - α * (x - y)) * (β * (x - y) - (φ x - φ y))) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [h]
  constructor <;> intro hle <;> linarith

/-- A monotone function that moves no two points further apart is slope-restricted on `[0, 1]`. -/
private theorem slopeRestricted_zero_one_of {φ : ℝ → ℝ} (hmono : Monotone φ)
    (hlip : ∀ x y, |φ x - φ y| ≤ |x - y|) : SlopeRestricted 0 1 le_rfl zero_le_one φ := by
  intro x y hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  constructor
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact div_nonneg_of_nonpos (by linarith [hmono h.le]) (by linarith)
    · exact div_nonneg (by linarith [hmono h.le]) (by linarith)
  · have habs : |(φ x - φ y) / (x - y)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hd)]
      exact hlip x y
    exact (le_abs_self _).trans habs

/-- A differentiable function whose derivative lies in `[α, β]` is slope-restricted on
`[α, β]`, by the mean value theorem. -/
private theorem slopeRestricted_of_hasDerivAt {α β : ℝ} {φ f' : ℝ → ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hφ : ∀ x, HasDerivAt φ (f' x) x) (hlo : ∀ x, α ≤ f' x) (hhi : ∀ x, f' x ≤ β) :
    SlopeRestricted α β hα hαβ φ := by
  have key : ∀ a b, a < b → α ≤ (φ b - φ a) / (b - a) ∧ (φ b - φ a) / (b - a) ≤ β := by
    intro a b hab
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope φ f' hab
      (fun x _ => (hφ x).continuousAt.continuousWithinAt) (fun x _ => hφ x)
    exact ⟨hc ▸ hlo c, hc ▸ hhi c⟩
  intro x y hxy
  rcases lt_or_gt_of_ne hxy with h | h
  · have hsym : (φ x - φ y) / (x - y) = (φ y - φ x) / (y - x) := by
      rw [← neg_sub (φ y), ← neg_sub y, neg_div_neg_eq]
    rw [hsym]
    exact key x y h
  · exact key y x h

/-- **ReLU is slope-restricted on `[0, 1]`.** The rectified linear unit
$\mathrm{relu}(x) = \max(x, 0)$ is slope-restricted on $[0, 1]$.

Source: Fazlyab et al., NeurIPS 2019, §2.2, p. 4. -/
theorem slopeRestricted_relu : SlopeRestricted 0 1 le_rfl zero_le_one DepthSeparation.relu :=
  slopeRestricted_zero_one_of (fun _ _ h => max_le_max h le_rfl)
    (fun x y => abs_max_sub_max_le_abs x y 0)

/-- **The hyperbolic tangent is slope-restricted on `[0, 1]`.**

Source: Fazlyab et al., NeurIPS 2019, §2.2, p. 4. -/
theorem slopeRestricted_tanh : SlopeRestricted 0 1 le_rfl zero_le_one Real.tanh := by
  have hderiv : ∀ x, HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    intro x
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have hfun : Real.sinh / Real.cosh = Real.tanh := by
      funext y; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
    rw [hfun] at h
    convert h using 1
    field_simp
    rw [Real.cosh_sq]
    ring
  refine slopeRestricted_of_hasDerivAt le_rfl zero_le_one hderiv
    (fun x => by positivity) (fun x => ?_)
  rw [div_le_one (by positivity)]
  nlinarith [Real.one_le_cosh x]

/-- **The logistic sigmoid is slope-restricted on `[0, 1]`.** The sigmoid
$\sigma(x) = 1/(1 + e^{-x})$ is slope-restricted on $[0, 1]$.

Source: Fazlyab et al., NeurIPS 2019, §2.2, p. 4. -/
theorem slopeRestricted_sigmoid : SlopeRestricted 0 1 le_rfl zero_le_one Real.sigmoid :=
  slopeRestricted_of_hasDerivAt le_rfl zero_le_one Real.hasDerivAt_sigmoid
    (fun x => mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))
    (fun x => by nlinarith [Real.sigmoid_nonneg x, Real.sigmoid_le_one x])

end Cslib.MachineLearning.Robustness
