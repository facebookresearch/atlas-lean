/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Consumer.DemandUniqueness
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Nash bargaining: strict quasi-concavity of the Nash product

A wanted statement for two-person bargaining problems whose feasible set is a compact convex
subset of the plane that contains the disagreement point and a pair strictly better than it for
both players. Its hypotheses are explicit binders: the library's bargaining problems
(`MathlibExt.GameTheory.NashBargaining.Problem`) assume instead that every feasible pair is at
least the disagreement point, which need not be feasible.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.NashBargainingSolution

/-- **The Nash product is strictly quasi-concave where both players gain.** Let $S$ be a compact
convex subset of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the first and second
coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of $S$, and assume that
some $s \in S$ satisfies $s_1 > d_1$ and $s_2 > d_2$. Let
$S_{>d} = \{s \in S : s_1 > d_1 \text{ and } s_2 > d_2\}$, and let
$H(s) = (s_1 - d_1)(s_2 - d_2)$ for every point $s$ of the plane. Then $H$ is strictly
quasi-concave on $S_{>d}$: the set $S_{>d}$ is convex, and $H(ax + by) > \min(H(x), H(y))$ for
all distinct $x, y \in S_{>d}$ and all real numbers $a, b > 0$ with $a + b = 1$.

Source: the hypotheses on $S$ and $d$ are the two-agent case of the definition of a bargaining
problem (p. 3), and $H$ is the product of the two players' gains over $d$, which the Nash
solution maximizes over the points of $S$ that are at least $d$ in both coordinates (p. 4), in
[W. Thomson, *Bargaining and the theory of cooperative games: John Nash and beyond* (Working Paper
No. 554, version of 3 September 2009, §2, pp. 3–4, pages 7–8 of the PDF)][thomson2009bargaining].
The source does not prove that $H$ is strictly quasi-concave on $S_{>d}$. -/
public theorem_wanted strictQuasiconcaveOn_nashProduct {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S) (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) :
    MathlibExt.Economics.Consumer.StrictQuasiconcaveOn {s ∈ S | d.1 < s.1 ∧ d.2 < s.2}
      fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2)

end MathlibExt.GameTheory.NashBargainingSolution
