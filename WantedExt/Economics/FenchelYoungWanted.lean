/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.FenchelMoreau
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Fenchel–Young inequality and its equality case (wanted)

The Fenchel–Young gap $f(v) + f^*(w) - v \cdot w$ is nonnegative on the effective
domain, and vanishes exactly at subgradients, for a proper lower semicontinuous convex
$f$ on $\mathbb{R}^n$. The conjugate is the repository's `fenchelConj` at the inner-product
functional; the subgradient condition is stated with the inner product, as on the source page.
-/

@[expose] public section

namespace WantedExt.Economics.FenchelYoungWanted

open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.FenchelMoreau

/-- **Fenchel–Young inequality and its equality case.** Let $f$ be a proper lower semicontinuous
convex function on $\mathbb{R}^n$ (here `EuclideanSpace ℝ (Fin n)`), valued in $[-\infty, \infty]$:
proper means $f$ never takes the value $-\infty$ (`hf_not_bot`) and is finite somewhere
(`hf_not_top`); convex means the real-threshold epigraph is convex (`hf_convex`). Write
$f^*(w) = \sup_u (w \cdot u - f(u))$ for the Fenchel conjugate (`fenchelConj` at `innerSL ℝ w`).
For every $v$ with $f(v) < \infty$ (`hv : f v ≠ ⊤`) and every $w$,
$f(v) + f^*(w) - v \cdot w \ge 0$, with equality if and only if $w$ is a subgradient of $f$
at $v$, that is, $f(u) \ge f(v) + w \cdot (u - v)$ for every $u$.

Source: A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium*, Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 3, (3.4), (3.10) and (3.11), where the fact is
quoted from R. T. Rockafellar and R. J-B. Wets, *Variational Analysis*, 11.5. -/
public theorem_wanted fenchelYoung_inequality_eq_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EReal)
    (hf_not_bot : ∀ x, f x ≠ ⊥)
    (hf_not_top : ∃ x, f x ≠ ⊤)
    (hf_convex : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f)
    (v w : EuclideanSpace ℝ (Fin n)) (hv : f v ≠ ⊤) :
    (0 : EReal) ≤ f v + fenchelConj f (innerSL ℝ w) - ((⟪v, w⟫_ℝ : ℝ) : EReal) ∧
      (f v + fenchelConj f (innerSL ℝ w) - ((⟪v, w⟫_ℝ : ℝ) : EReal) = 0 ↔
        ∀ u, f v + (((⟪w, u - v⟫_ℝ : ℝ)) : EReal) ≤ f u)

end WantedExt.Economics.FenchelYoungWanted
