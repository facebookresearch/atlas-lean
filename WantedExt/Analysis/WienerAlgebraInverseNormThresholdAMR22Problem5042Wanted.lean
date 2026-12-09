/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bounding inverses in the analytic Wiener algebra (Hayman–Lingham Problem 5.42)

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Problem 5.42 (H. S. Shapiro):
for `f = ∑ aₙ zⁿ` with `∑ |aₙ| = 1`, `|f| ≥ δ > 0` in the unit disc and `1/f = ∑ bₙ zⁿ`, what is the
infimum of those `δ` for which `M = ∑ |bₙ|` can be bounded in terms of `δ`? (A likely guess is
`1/2`.)
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

namespace MathlibExt.Analysis.WienerAlgebraInverseNormThresholdAMR22Problem5042Wanted

/-!
Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 5.42 (H. S. Shapiro). UnsolvedMath record UM-02305042
(`AMR-022-5042`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`InverseBounded δ` says that some `M` bounds `∑ |bₙ|` (all partial sums) for every `f = ∑ aₙ zⁿ`
with `∑ |aₙ| ≤ 1` and `|f| ≥ δ` on the open disc; the coefficients `bₙ` of `1/f` are characterized
by `HasSum` on the open disc. The normalization `∑ |aₙ| ≤ 1` is Nikolski's (`‖f‖_{W₊} ≤ 1` in his
definition (0.2.5) of `c₁(δ)`); the problem normalizes `∑ |aₙ| = 1`. The answer is stated as `sInf
{δ > 0 | InverseBounded δ} = 1/2`, Nikolski's `δ₁(W₊, 𝔻) = 1/2`; for `f ∈ W₊`, `|f| ≥ δ` on the open
disc is the same as on the closed disc of bounded characters of `ℤ₊` used there.
-/

/-- `M` bounds the inverse coefficients at level `δ`: whenever `f(z) = ∑ aₙ zⁿ` has
`∑ |aₙ| ≤ 1` (Nikolski's normalization `‖f‖_{W₊} ≤ 1`) and `|f(z)| ≥ δ` on the unit disc, the
Taylor coefficients `bₙ` of `1 / f` satisfy `∑ |bₙ| ≤ M` (stated for all partial sums). -/
def InverseBoundedBy (δ M : ℝ) : Prop :=
  ∀ a b : ℕ → ℂ, Summable (fun n => ‖a n‖) → ∑' n, ‖a n‖ ≤ 1 →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖∑' n, a n * z ^ n‖) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n => b n * z ^ n) (∑' n, a n * z ^ n)⁻¹) →
    ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖b n‖ ≤ M

/-- `∑ |bₙ|` can be bounded in terms of `δ`: one constant `M`, depending on `δ` only, satisfies
`∑ |bₙ| ≤ M` for every eligible `f` at once (`InverseBoundedBy δ M`), while the norm `∑ |bₙ|`
itself varies with `f`. -/
def InverseBounded (δ : ℝ) : Prop :=
  ∃ M : ℝ, InverseBoundedBy δ M

/-- Hayman–Lingham Problem 5.42 (H. S. Shapiro), answered in Nikolski's normalization: the infimum
of those `δ > 0` for which the norms `∑ |bₙ|` can be bounded in terms of `δ` (`InverseBounded δ`:
`∑ |bₙ| ≤ M_δ` for every eligible `f`, with one `M_δ` for all of them, not one per `f`) is `1 / 2`.
The order of quantifiers matters: for a single `f ∈ W₊` with `|f| ≥ δ > 0` on the disc, `1 / f`
always has absolutely summable coefficients by Wiener's lemma, so a bound depending on `f` would
change the question. -/
def criticalDeltaIsOneHalf : Prop :=
  sInf {δ : ℝ | 0 < δ ∧ InverseBounded δ} = 1 / 2

/--
**Nikolski's critical constant 1/2 for the analytic Wiener algebra.**
For $f(z) = \sum a_n z^n$ with $\sum |a_n| \le 1$ and $|f(z)| \ge \delta$ on the open unit disc,
write $1/f(z) = \sum b_n z^n$. The infimum of the $\delta > 0$ for which one constant $M$ bounds
$\sum |b_n|$ for every such $f$ is $1/2$.

Source claims: N. Nikolski, In search of the invisible spectrum, Ann. Inst. Fourier 49 (1999),
Theorem B, pp. 1932–1933: "$\delta_1(A, \hat S_b) = 1/2$ and
$c_1(\delta, A, \hat S_b) = 1/(2\delta - 1)$ for $1/2 < \delta \le 1$. In particular,
$\delta_1(W_+, \bar{\mathbb D}) = 1/2$; $c_1(\delta, W_+, \bar{\mathbb D}) = 1/(2\delta - 1)$
$(1/2 < \delta \le 1)$ for the analytic Wiener algebra $W_+$". W. K. Hayman and E. F. Lingham,
*Research Problems in Function Theory*, Fiftieth Anniversary Edition (2019), arXiv:1809.07200v2,
Problem 5.42 (H. S. Shapiro), pp. 101–102: "(b) if $\delta < \frac12$, $M$ cannot be bounded in
terms of $\delta$ (Katznelson (no citation)). (c) if $\delta > 2^{-\frac12}$, $M$ can be bounded in
terms of $\delta$ (Katznelson (no citation), Newman (no citation)). What is the infimum of those
$\delta$ such that $M$ can be bounded in terms of $\delta$? (A likely guess is $\frac12$)."

Source: N. Nikolski, In search of the invisible spectrum, Ann. Inst. Fourier (Grenoble) 49 (1999),
no. 6, 1925–1998, Theorem B and §2.3.1, pp. 1932–1933 and 1953, <https://doi.org/10.5802/aif.1743>,
in the normalization $\sum |a_n| \le 1$; W. K. Hayman and E. F. Lingham, *Research Problems in
Function Theory*, Fiftieth Anniversary Edition (2019), arXiv:1809.07200v2, Problem 5.42, pp.
101–102.
-/
public theorem_wanted criticalDeltaIsOneHalf_holds : criticalDeltaIsOneHalf

end MathlibExt.Analysis.WienerAlgebraInverseNormThresholdAMR22Problem5042Wanted
