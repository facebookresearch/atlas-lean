/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Detour bound in a sector

For distinct points `u, v` of the Euclidean plane `ℂ` with `r = ‖u - v‖`, and a closed sector
about `u` of radius `r` whose angular interval `[γ₁, γ₂]` contains the direction `φ` of `v - u`
and satisfies `α = max (φ - γ₁) (γ₂ - φ) < π / 3`, every point `w ≠ u` of the sector satisfies
`‖v - w‖ < r` and `‖u - w‖ / (r - ‖v - w‖) ≤ 1 / (1 - 2 sin (α / 2))`.

Reference: J. Li and W. Zhan, *Almost All Even Yao-Yao Graphs Are Spanners*, ESA 2016, §2,
Lemma 3 and Corollary 4, pp. 62:4–62:5, <https://doi.org/10.4230/LIPIcs.ESA.2016.62>.
-/

@[expose] public section

namespace WantedExt.Geometry.SectorDetourBoundWanted

/-- **Detour bound in a sector.** Identify the Euclidean plane with `ℂ` and its norm. Let
$u, v \in \mathbb{C}$ be distinct points and put $r = \|u - v\|$. Let real numbers $\varphi$,
$\gamma_1$, $\gamma_2$ be a common angular lift: $v = u + r e^{i\varphi}$, so $\varphi$ is a
polar angle of the direction from $u$ to $v$, and $\gamma_1 \le \varphi \le \gamma_2$. The closed
sector about $u$ cut off at radius $r$ with angular interval $[\gamma_1, \gamma_2]$ is the set of
points $u + \rho e^{i\theta}$ with $0 \le \rho \le r$ and $\gamma_1 \le \theta \le \gamma_2$.
Suppose $\alpha = \max\{\varphi - \gamma_1, \gamma_2 - \varphi\} < \pi/3$. Then every point
$w \ne u$ of the closed sector satisfies $\|v - w\| < r$ and

$$\frac{\|u - w\|}{r - \|v - w\|} \le \frac{1}{1 - 2\sin(\alpha/2)}.$$

Under these hypotheses neither denominator is zero, so Lean's convention $x / 0 = 0$ does not
affect the statement. The hypotheses $u \ne v$ and $\gamma_1 \le \varphi \le \gamma_2$ are the
page's and carry a leading underscore because the statement holds without them: for $u = v$ the
sector is $\{u\}$, and every angle $\theta$ of the sector satisfies $|\theta - \varphi| \le \alpha$
in any case.

Source: J. Li and W. Zhan, *Almost All Even Yao-Yao Graphs Are Spanners*, ESA 2016, §2,
Corollary 4 (with Lemma 3), pp. 62:4–62:5, <https://doi.org/10.4230/LIPIcs.ESA.2016.62>.
Corollary 4 states the bound for $w \ne u$ in the open disk of radius $r$ about $u$ intersected
with the half-open angular interval $[\gamma_1, \gamma_2)$. The source does not prove the bound
on the rest of the closed sector, or the inequality $\|v - w\| < r$ as a separate statement. -/
public theorem_wanted sector_detour_bound {u v : ℂ} (_huv : u ≠ v) {φ γ₁ γ₂ : ℝ}
    (hv : v = u + (‖u - v‖ : ℂ) * Complex.exp (φ * Complex.I))
    (_hγ₁ : γ₁ ≤ φ) (_hγ₂ : φ ≤ γ₂)
    (hα : max (φ - γ₁) (γ₂ - φ) < Real.pi / 3)
    {w : ℂ} (hw : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ρ ≤ ‖u - v‖ ∧ γ₁ ≤ θ ∧ θ ≤ γ₂ ∧
      w = u + (ρ : ℂ) * Complex.exp (θ * Complex.I))
    (hwu : w ≠ u) :
    ‖v - w‖ < ‖u - v‖ ∧
      ‖u - w‖ / (‖u - v‖ - ‖v - w‖) ≤ 1 / (1 - 2 * Real.sin (max (φ - γ₁) (γ₂ - φ) / 2))

end WantedExt.Geometry.SectorDetourBoundWanted
