# VC dimension characterizes PAC learnability of partial concept classes

Let $H \subseteq \{0,1,\star\}^X$ be a nonempty partial concept class. Assume throughout that the empirical minima $\min_{h \in H} \widehat{\mathrm{er}}_S(h)$, the risks of the hypotheses and of the learners used, and the events formed from them are measurable. Then the following are equivalent:

- $\mathrm{VC}(H) < \infty$;
- $H$ is PAC learnable in the realizable setting;
- $H$ is agnostically PAC learnable.

When $\mathrm{VC}(H) = d$ and the distribution $P$ is $H$-realizable, majority votes of one-inclusion-graph predictors trained on prefixes of a sample $S \sim P^n$ have classification error at most $9.64\big(d/n + \log(2/\delta)/n\big)$ with probability at least $1-\delta$, so $H$ is learnable in the realizable setting from $O\big((d + \log(1/\delta))/\varepsilon\big)$ examples. These ordinary-error bounds need realizability: on a single point with an independent fair label every classifier errs with probability $1/2$. In the agnostic setting for partial classes the benchmark is the approximation error

$$
\mathrm{er}_P(H) = \lim_{n \to \infty} \mathbb{E}_{S \sim P^n}\Big[\min_{h \in H} \widehat{\mathrm{er}}_S(h)\Big],
$$

where $\widehat{\mathrm{er}}_S(h)$ is the fraction of examples $(x_i, y_i)$ of $S$ with $h(x_i) \ne y_i$ (a value $\star$ counts as an error); the limit exists, $\mathrm{er}_P(H) \le \inf_{h \in H} \mathrm{er}_P(h)$, and $\mathrm{er}_P(H) = 0$ exactly when $P$ is realizable. Agnostic PAC learnability asks for a sample size $M(\varepsilon, \delta)$ and a learner $A$ with $\mathrm{er}_P(A(S)) \le \mathrm{er}_P(H) + \varepsilon$ with probability at least $1 - \delta$ over $S \sim P^{M(\varepsilon,\delta)}$, for every distribution $P$ on $X \times \{0,1\}$. This differs from the total-class formulation, whose benchmark is $\inf_{h \in H} \mathrm{er}_P(h)$; the source notes that its agnostic results also hold with that benchmark. The realizable bound is an upper bound for each class, optimal only in the worst case: for every $d \ge 1$ some class of VC dimension $d$ needs $\Omega\big((d + \log(1/\delta))/\varepsilon\big)$ examples for $\varepsilon, \delta$ below absolute constants, while a particular class can need far fewer (the two constants on one point need a single example).

## Proof sketch

Necessity follows from the usual shattering lower bound applied to a shattered set. For sufficiency, uniform convergence and ERM are unavailable, so one uses the one-inclusion graph predictor on the projection of $H$ to the sample plus the test point; the partial class projected to $n+1$ points has a one-inclusion graph orientation with out-degree at most $d$, which gives expected error $d/(n+1)$, and confidence boosting gives a high-probability bound, though not the optimal one; aggregating the predictors trained on prefixes and converting their leave-one-out bound into a high-probability bound gives the optimal upper bound. The agnostic case reduces to the realizable case by sample compression of size $\tilde O(d \log n)$.

## Depends on

- [Partial concept classes and their VC and Littlestone dimensions](partial-concept-class.md)

## Proof depends on

- [Shattering lower bound for PAC learning](../../../../generalization-bounds-and-concentration/shattering-lower-bound-for-pac-learning.md)
- [Haussler-Littlestone-Warmuth expected error bound for the one-inclusion predictor](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/one-inclusion-predictor-error-bound.md)
- [Leave-one-out bounds give optimal high-probability risk bounds for aggregated learners](../optimal-pac-learners-beyond-uniform-convergence/leave-one-out-to-high-probability.md)

## Related topics

- [Agnostic PAC learnability with one learner for all sample sizes](../../../agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md): the total-class formulation with the infimum benchmark.

## Sources

- N. Alon, S. Hanneke, R. Holzman, S. Moran, "A Theory of PAC Learnability of Partial Concept Classes", FOCS (2021), arXiv:2107.08444, Definition 2 and Theorem 3; [arXiv:2107.08444v2](https://arxiv.org/pdf/2107.08444v2), Appendix C.2, pp. 33 to 35: the approximation error, Definition 38, Lemma 39, footnote 12 and Theorem 40.
- I. Aden-Ali, Y. Cherapanamjeri, A. Shetty, N. Zhivotovskiy, "Optimal PAC Bounds without Uniform Convergence", FOCS (2023), arXiv:2304.09167, Corollary 2.10.
