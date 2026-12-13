/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.YieldOptimization
public import Mathlib.Order.Filter.Extr

@[expose] public section

open Matrix

namespace WantedExt.Biology.SubstrateUptakeWanted

open WantedExt.Biology.YieldOptimizationWanted

/-- **Substrate uptake at yield-optimal and rate-optimal states.**
Let $m,n \in \mathbb{N}$, $A \in \mathbb{R}^{m \times n}$ and $b \in \mathbb{R}^m$.
Let $P = \{ x \in \mathbb{R}^n : A x \le b \}$ be a nonempty flux polyhedron
(steady state $Sx = 0$, irreversibilities and any further linear constraints such as uptake
bounds, written as inequalities) and let $c, d \in \mathbb{R}^n$. The **yield**

$$Y(x) = \frac{c^{\mathsf T} x}{d^{\mathsf T} x}$$

is defined on $D = \{ x : d^{\mathsf T} x > 0 \}$; typically $c$ weights product fluxes and
$d$ substrate uptake fluxes. **Yield optimization** is the linear-fractional program (LFP)

$$\max_{x \in P_{>}} Y(x), \qquad P_{>} = \{ x \in P : d^{\mathsf T} x > 0 \},$$

in contrast to rate optimization $\max_{x \in P} c^{\mathsf T} x$ (flux balance analysis).

A **rate-optimal** solution is a maximizer $x^*_r$ of $c^{\mathsf T}x$ over $P$
(flux balance analysis), and a **yield-optimal** solution is a maximizer $x^*_y$ of $Y$ over
$P_{>}$. Suppose $x_r^*, x_y^* \in P$ with $d^{\mathsf T}x_r^* > 0$ and
$d^{\mathsf T}x_y^* > 0$. If $c^{\mathsf T}x^*_r \ge c^{\mathsf T}x^*_y > 0$ and
$Y(x^*_y) \ge Y(x^*_r) > 0$, then $d^{\mathsf T}x^*_r \ge d^{\mathsf T}x^*_y$: the
substrate uptake in yield-optimal states is never larger than the substrate uptake in
rate-optimal states.

Source: S. Klamt, S. Müller, G. Regensburger and J. Zanghellini,
"A mathematical framework for yield (vs. rate) optimization in constraint-based modeling
and applications in metabolic engineering", Metabolic Engineering (2018), Section 2.2,
Eq. (5), and Section 2.2.1, Eqs. (7)–(12) and the paragraph after Eq. (12),
https://doi.org/10.1016/j.ymben.2018.02.001, PMCID PMC5992331. -/
theorem_wanted substrateUptake_yieldOptimal_le_rateOptimal (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c d x_r x_y : Fin n → ℝ)
    (hP : (fluxPolyhedron A b).Nonempty)
    (hr_mem : x_r ∈ fluxPolyhedron A b) (hy_mem : x_y ∈ fluxPolyhedron A b)
    (hr_uptake : 0 < d ⬝ᵥ x_r) (hy_uptake : 0 < d ⬝ᵥ x_y)
    (hr_opt : IsMaxOn (fun x => c ⬝ᵥ x) (fluxPolyhedron A b) x_r)
    (hy_opt : IsMaxOn (fluxYield c d) (positiveFluxes A b d) x_y)
    (hrate : c ⬝ᵥ x_y ≤ c ⬝ᵥ x_r) (hproduct : 0 < c ⬝ᵥ x_y)
    (hyield : fluxYield c d x_r ≤ fluxYield c d x_y)
    (hyield_pos : 0 < fluxYield c d x_r) :
    d ⬝ᵥ x_y ≤ d ⬝ᵥ x_r

end WantedExt.Biology.SubstrateUptakeWanted
