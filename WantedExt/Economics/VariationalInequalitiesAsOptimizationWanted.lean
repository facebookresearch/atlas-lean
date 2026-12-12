/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.FenchelMoreau
public import WantedExt.Economics.FenchelYoungWanted
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Economics.VariationalInequalitiesAsOptimizationWanted

open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.FenchelMoreau

/-- **Variational inequalities as optimization.** Let $f : \mathbb{R}^n \to [-\infty,\infty]$
be proper, lower semicontinuous and convex: $f$ is nowhere $-\infty$ (`hf_not_bot`), finite
somewhere (`hf_not_top`), and its real-threshold epigraph is convex (`hf_convex`). Let $F$
map the effective domain $\operatorname{dom} f = \{v : f(v) \ne +\infty\}$ into $\mathbb{R}^n$,
represented by the domain subtype. Put
$\varphi(v) = f(v) + f^*(-F(v)) + v \cdot F(v)$, with all arithmetic in `EReal` and
$f^*(w)$ represented by `fenchelConj f (innerSL ℝ w)`.

Then $\varphi(v) \ge 0$ on the effective domain, and $-F(v) \in \partial f(v)$ if and only if
$\varphi(v) = 0$. Subgradient membership means
$f(v) + (-F(v)) \cdot (u-v) \le f(u)$ for every $u \in \mathbb{R}^n$ (`solves`). A solution
exists exactly when the minimum of $\varphi$ is attained with value zero. When a solution
exists, the solutions are precisely the minimizers of $\varphi$ over the effective domain;
`IsMinOn φ Set.univ v` means $\varphi(v) \le \varphi(u)$ for every domain point $u$.

Source: A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium*, Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 3, Proposition 2, (3.12)–(3.13), page 39. -/
public theorem_wanted variationalInequality_optimization {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EReal)
    (hf_not_bot : ∀ x, f x ≠ ⊥)
    (hf_not_top : ∃ x, f x ≠ ⊤)
    (hf_convex : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f)
    (F : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤} → EuclideanSpace ℝ (Fin n)) :
    let φ : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤} → EReal := fun v =>
      f v + fenchelConj f (innerSL ℝ (-F v)) +
        ((⟪(v : EuclideanSpace ℝ (Fin n)), F v⟫_ℝ : ℝ) : EReal)
    let solves : {v : EuclideanSpace ℝ (Fin n) // f v ≠ ⊤} → Prop := fun v =>
      ∀ u : EuclideanSpace ℝ (Fin n),
        f v + ((⟪-F v, u - (v : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℝ) : EReal) ≤ f u
    (∀ v, (0 : EReal) ≤ φ v) ∧
      (∀ v, solves v ↔ φ v = 0) ∧
      ((∃ v, solves v) ↔ ∃ v, φ v = 0 ∧ IsMinOn φ Set.univ v) ∧
      ((∃ v, solves v) → ∀ v, solves v ↔ IsMinOn φ Set.univ v)

end WantedExt.Economics.VariationalInequalitiesAsOptimizationWanted
