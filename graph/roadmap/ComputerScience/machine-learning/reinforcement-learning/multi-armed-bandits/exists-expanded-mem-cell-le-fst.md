# Depth reached by StoSOO along an optimal branch

Let `(X_{h,i}, x_{h,i})` be a hierarchical
partition `P` of a set `X` with branching factor `K`, let `ℓ` be a semi-metric on `X`, and let
`f : X → ℝ` be locally smooth around a maximizer `x* ∈ X` with respect to `ℓ`: `f x ≤ f x*` and
`f x* - f x ≤ ℓ x x*` for every `x ∈ X`. Let `f* = f x*`, and let `w` bound the diameters of the
cells (`BoundsDiameters`). Let `k`, `H`, `n` and `m` be integers with `4 K H m ≤ k`, such that
at most `m` nodes of depth at most `H - 1` have the same center, and let `δ` be a real number.
Consider a run of StoSOO (`IsRun`) with `k` evaluations of a point before its node is expanded,
maximal depth `H`, budget `n`, confidence level `δ`, a rule to break ties and rewards `(y_j)`, and
let `ε = (log (n k / δ) / (2 k)) ^ (1/2)` (`eps`). Assume that after every step of StoSOO with
these parameters, rule and rewards that has made at most `n` evaluations, the estimates are
accurate for `f` (`Accurate`): at every point `x` evaluated `u ≥ 1` times, the average of the
rewards differs from `f x` by at most `(log (n k / δ) / (2 u)) ^ (1/2)`. For `l ≥ 1` let
`I_l = {i : 0 ≤ i ≤ K ^ l - 1, f (x_{l,i}) + 3 w l ≥ f*}`. Let `h` be an integer with `0 ≤ h ≤ H`
and `2 ε (K H m) ^ (1/2) ≤ w h`, and `t ≤ n` an integer with
`t > 2 (k + H) + 2 k H ∑_{l=1}^{h} |I_l|`. Then after some step at which fewer than `t` evaluations
have been made, the tree has an expanded node whose cell contains `x*` and whose depth is at least
`h`. The powers `1/2` are real powers.

The sources' statement is corrected here. The 2013 paper's Lemma 2 (p. 23) reads: "Let depth h ∈ \{0,
h_max\} be any depth and: t_h ≝ (k + 1)h_max(|I^ε_0| + |I^ε_1| + · · · + |I^ε_h|). After we evaluated
at least t ≥ t_h nodes, then in the event ξ, the depth h\*\_t of the deepest node in the optimal
branch is at least h, i.e., h\*\_t ≥ h.", with "I^ε_h ≝ \{nodes ◦[h, i] such that f(x\_\{h,i\}) + w(h) +
2ε ≥ f*\}" (Definition 2, p. 23). The monograph (HAL version hal-00747575v5, Section 4.2.1) reduces
StoSOO to an "ε-optimistic" SOO whose evaluations are the expansions, since "The sampling budget
(the number of nodes that are expanded) is now at least m = n/k" (pp. 78–79), and applies to it its
Lemma 4.4 (p. 79), which reads: "For any depth 0 ≤ h ≤ h_max(t), whenever t ≥ h_max(t)(|I^ε_0| +
|I^ε_1| + · · · + |I^ε_h|), we have h\*\_t ≥ h.", with "I^ε_h ≝ \{nodes (h, i) such that f(x\_\{h,i\}) +
δ(h) + ε ≥ f*\}" and "(proof not reproduced)". The 2013 lemma and the monograph's reduction fail for
StoSOO; Lemma 4.4 concerns the ε-optimistic SOO, and the example below does not refute it there. On
`[0, 1)` with the `4`-adic partition and the midpoints as centers, `ℓ x y = 4 |x - y|`,
`f x = max 0 (1 - 4 |x - 1/8|)`, `w l = 4 ^ (1 - l) / 2`, rewards equal to the values of `f` at the
evaluated points (so that the estimates are exact), `k = 200`, `H = h_max = 1`, `δ = 0.1` and the
budget `n = 402`, we have `ε ≈ 0.18`, `|I^ε_0| = |I^ε_1| = 1` and `t_1 = 402`, but a simulation of
the run shows that it makes its `402` evaluations, and a single expansion, fewer than `n / k`,
without expanding the node of depth `1` that contains `x* = 1/8`; a run of budget `416` expands it.
The proof of the 2013 lemma (p. 23) counts traversals: "Each traversal of the tree in the StoSOO
algorithm selects one of these nodes for evaluation. Since k evaluations are required before the
expansion, after (k + 1)|I^ε\_\{h'+1\}| traversals, ◦[h' + 1, i*] must have been expanded. To guarantee
this many traversals, we need (k + 1)h_max|I^ε\_\{h'+1\}| evaluations", where `k + 1` counts the `k`
evaluations and the expansion of a node. A traversal can instead evaluate a node outside the
expansion set: a node not yet evaluated, whose b-value is `+∞`, or one whose width is still large.
The monograph's estimate of at least `n / k` expansions leaves out the same evaluations, those that
no expansion follows. Here the count is `2 (k + H) + 2 k H ∑_{l=1}^{h} |I_l|`, with `I_l` defined
with `3 w l`, which contains `I^ε_l` when `ε ≤ w l`; the depth is the constant `H`, as in StoSOO
here; and the two hypotheses `4 K H m ≤ k` and `2 ε (K H m) ^ (1/2) ≤ w h` bound the evaluations
that are not followed by an expansion. The integer `m` accounts for nodes that share their center,
such as a child with the center of its parent; `m = 1` when the centers of the nodes of depth at
most `H - 1` are
distinct.

In Lean, `hf` is the local smoothness around `x*`, `hm` says that for every `x` at most `m` nodes
`a` of `nodesUpTo K (H - 1)` have `point P a = x`, and `hacc` is the accuracy of the estimates
after every step `j` of StoSOO, whose state is `state P k H τ (bValue P k n δ y) j`, with at most
`n` evaluations. `I_l` is the finite set of the indices `i : Fin (K ^ l)` with
`f x* ≤ f (P.center l i) + 3 * w l`, and the conclusion reads: some step `j` has fewer than `t`
evaluations and an expanded node `a` of its tree with `x* ∈ P.cell a.1 a.2` and `h ≤ a.1`. As
`t ≤ n`, that step comes before the last evaluation of the run. With `h*_t` the largest depth of
an expanded node whose cell contains `x*` after `t` evaluations, the conclusion gives `h*_t ≥ h`,
the form in which the sources state it. A run has `H ≥ 1` (`IsRun.one_le_maxDepth`): for `H = 0`
there is a single center, and the budget `n ≤ k` would contradict `k + 1 ≤ n`.
