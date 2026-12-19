# Fixed-stretch optimality of RRT* with the repaired radius

Theorem 1 of Solovey et al. concerns a point goal and a fixed tolerance. Let $d\ge 2$ be an integer and let $s,t$ lie in a measurable free set $F\subseteq[0,1]^d$ of positive Lebesgue measure $|F|$. Assume robust feasibility: some continuous path from $s$ to $t$ has a whole Euclidean neighbourhood of positive radius in $F$. Write $c^*$ for the infimum of the lengths of all such paths, each allowed its own radius. Length is the supremum of the sums of successive Euclidean distances over partitions of the path parameter interval $[0,1]$.

Fix a steering limit $\eta>0$, a stretch tolerance $0<\varepsilon<1$, $0<\theta<1/4$ and $0<\mu<1$. With $\zeta_d$ the volume of the Euclidean unit ball, choose a constant

$$
\gamma\ge (2+\theta)\left(
\frac{(1+\varepsilon/4)c^*|F|}{(d+1)\theta(1-\mu)\zeta_d}
\right)^{1/(d+1)}.
$$

Run RRT\* with independent uniform samples from $F$, using $\min\{\eta,r(m)\}$ for the neighbour search at the current vertex count $m$, where $r(m)=\gamma(\log(m)/m)^{1/(d+1)}$. The run returns a tree, and the stated sampling model does not make $t$ a vertex of it, while the cited proof uses a final vertex equal to $t$. So the limit below is not established for the stated output. It needs a terminal rule that turns the tree after $n$ iterations into a path from $s$ to $t$, the length $L_n$ of that path with $L_n=+\infty$ when the rule gives none, and a proof that $L_n$ is a measurable function of the samples. For such a terminal cost, the question is whether

$$
\lim_{n\to\infty}\Pr\{L_n\le (1+\varepsilon)c^*\}=1.
$$

This is a one-sided probability bound for the chosen $\varepsilon$, with the coefficient allowed to depend on it, not an almost-sure convergence assertion. The exponent $1/(d+1)$ in place of $1/d$ accounts for the order of arrival of the samples.

## Expansion

- Specify the terminal rule from the returned tree to a path ending at $t$, its length $L_n$ with the value $+\infty$ on failure, and the measurability of $L_n$; include the terminal connection in the cost comparison and the case $s=t$.
- Establish the coverage event of Lemma 1 for samples drawn uniformly from $F$. The [probabilistic completeness of RRT](probabilistic-completeness-of-rrt.md) samples uniformly from the cube and bounds the probability of reaching a goal region, so it does not give that every ball of the finer cover holds a vertex after the initial fraction of the run.
- Give a cover of a robust path of length at most $(1+\varepsilon/4)c^*$ with both endpoints included, centre spacings at most $\theta r(n)/(2+\theta)$ and integer time windows after the initial fraction $\mu$ of the run.
- Justify acceptance of late samples near the path under steering, and bound the probabilities of missed balls in the assigned windows, including the smaller concentric balls, with the stated non-strict threshold on $\gamma$. Acceptance depends on the earlier tree, so conditioning on the acceptance event does not by itself make the accepted vertices independent uniform samples; the product form of the miss probabilities in (4) and in the proof of Lemma 3 needs its own justification.
- Combine the consecutive-ball cost comparisons with the bound on missed smaller balls to obtain the length estimate and the probability limit.

## Depends on

- [Point-goal RRT* with the repaired radius](rrt-star-repaired-radius-tree.md)
- [Path Problem](../configuration-spaces-for-motion-planning/path-problem.md)
- [Solution of a path problem](../configuration-spaces-for-motion-planning/is-solution.md)
- [Robustly feasible path problem](../planner-completeness-notions/robustly-feasible.md)
- [Is Robust Path](../../../not-yet-classified/robust-feasibility/is-robust-path.md)
- [Path Length](../../../not-yet-classified/robust-feasibility/path-length.md)
- [Robust Optimum](../../../not-yet-classified/robust-feasibility/robust-optimum.md)
- [Free Law](../../../not-yet-classified/robust-feasibility/free-law.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Solovey Optimal In Prob](../../../not-yet-classified/optimality/solovey-optimal-in-prob.md)

## Proof depends on

- [RRT* cost comparison across consecutive balls](rrt-star-consecutive-ball-cost.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Sources

- K. Solovey, L. Janson, E. Schmerling, E. Frazzoli and M. Pavone, *Revisiting the Asymptotic Optimality of RRT\**, ICRA 2020, [accepted manuscript](https://par.nsf.gov/servlets/purl/10192531), abstract (arrival order), §II, Definitions 1–3 and Algorithm 2 (length, robustness and tree), §IV, opening paragraph and Theorem 1, equations (2)–(3) (failure cost, parameters and target limit), Claim 1 and §IV.A, Definitions 4–6 and Lemmas 1–4 (steps to justify).
- M. Kleinbort, K. Solovey, Z. Littlefield, K. E. Bekris and D. Halperin, *Probabilistic completeness of RRT for geometric and kinodynamic planning with forward propagation*, [arXiv:1809.07051v2](https://arxiv.org/pdf/1809.07051v2), 2022, §III.A, Algorithm 1 and §III.B, proof of Theorem 1, p. 3 (cube sampling in the geometric RRT comparison).
