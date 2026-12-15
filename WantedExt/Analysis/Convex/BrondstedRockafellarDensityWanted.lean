/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import MathlibExt.Analysis.Convex.Subdifferential

/-!
# Brøndsted–Rockafellar theorem: subdifferentiability on a dense set

This file states, without proof, that a convex, lower semicontinuous, proper function `f` with
values in `(-∞, ∞]` on a real Banach space is, at every point, the lower limit of the function
equal to `f` where the convex subdifferential `MetaMathlibExt.convexSubdifferential f` is
nonempty and to `⊤` elsewhere; in particular, the points where the subdifferential is nonempty
are dense in the effective domain of `f`.

## References

* [A. Brøndsted and R. T. Rockafellar, *On the subdifferentiability of convex
  functions*][brondsted1965subdifferentiability]
-/

open Filter Topology

namespace MetaMathlibExt

open scoped Classical in
/-- **Brøndsted–Rockafellar theorem: subdifferentiability on a dense set.** Let $X$ be a real
Banach space and let $f : X \to [-\infty, \infty]$ satisfy $f(x) \ne -\infty$ for every $x \in X$.
Assume that $f$ is convex, in the sense that the set
$\{(x, r) \in X \times \mathbb{R} : f(x) \le r\}$ is convex, that $f$ is lower semicontinuous,
and that $f$ is proper: $f(x) \ne +\infty$ for some $x \in X$. For $x \in X$ let $\partial f(x)$
be the convex subdifferential of $f$ at $x$: the set of continuous linear functionals
$g : X \to \mathbb{R}$ such that $f(x)$ is finite and $f(x) + g(z - x) \le f(z)$ for every
$z \in X$. Write $\operatorname{dom} f = \{x : f(x) < \infty\}$ and
$\operatorname{dom} \partial f = \{x : \partial f(x) \ne \varnothing\}$, and let
$\tilde f(x) = f(x)$ for $x \in \operatorname{dom} \partial f$ and $\tilde f(x) = +\infty$
otherwise. Then:

- $f(y) = \liminf_{x \to y} \tilde f(x)$ for every $y \in X$, where the lower limit is the
  supremum, over the neighborhoods $U$ of $y$, of $\inf_{x \in U} \tilde f(x)$, so that the
  point $x = y$ is not excluded;
- $\operatorname{dom} f$ is contained in the closure of $\operatorname{dom} \partial f$; since
  $\operatorname{dom} \partial f \subseteq \operatorname{dom} f$, this says that
  $\operatorname{dom} \partial f$ is dense in $\operatorname{dom} f$;
- for every $y \in \operatorname{dom} f$ there is a sequence $(x_n)$ of points of
  $\operatorname{dom} \partial f$ with $x_n \to y$ and $f(x_n) \to f(y)$.

Properness is assumed as in the source, but the conclusion does not need it: if $f$ is
identically $+\infty$, then $\partial f(x) = \varnothing$ for every $x$ and the three clauses
hold trivially.

Source: [A. Brøndsted and R. T. Rockafellar, *On the subdifferentiability of convex functions*
(condition (A), p. 605; Section 4, Theorem 2, first part, and the proof of (A),
pp. 609–610)][brondsted1965subdifferentiability]. -/
public theorem_wanted brondsted_rockafellar_density {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → EReal} (hf_ne_bot : ∀ x, f x ≠ ⊥)
    (hf_convex : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) (hf_lsc : LowerSemicontinuous f)
    (_hf_proper : ∃ x, f x ≠ ⊤) :
    (∀ y, f y = liminf (fun x ↦ if (convexSubdifferential f x).Nonempty then f x else ⊤) (𝓝 y)) ∧
      {x | f x < ⊤} ⊆ closure {x | (convexSubdifferential f x).Nonempty} ∧
      ∀ y, f y < ⊤ → ∃ u : ℕ → X, (∀ n, (convexSubdifferential f (u n)).Nonempty) ∧
        Tendsto u atTop (𝓝 y) ∧ Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f y))

end MetaMathlibExt
