# Weak limits of martingale transport plans

Let $\mathcal K$ be a set of probability measures on $\mathbb R$ with uniformly integrable first moments, that is, $g(b) = \sup_{\rho \in \mathcal K} \int (|x| - b)^+\,d\rho(x) \to 0$ as $b \to \infty$; for instance a finite set of measures with finite first moment, or all $\rho$ with $\rho \preceq_C \bar\rho$ for a fixed $\bar\rho$.

1. A coupling $\pi$ of two probability measures with finite first moment is a [martingale transport plan](martingale-transport-plans.md) if and only if $\int \Delta(x)(y - x)\,d\pi(x, y) = 0$ for every bounded continuous $\Delta : \mathbb R \to \mathbb R$.
2. Every sequence of martingale transport plans whose marginals lie in $\mathcal K$ has a subsequence converging weakly to a martingale transport plan between the weak limits of the marginals. In particular, for probability measures $\mu, \nu$ with finite first moment, $\Pi_M(\mu, \nu)$ is compact for weak convergence.

## Depends on

- [Martingale transport plans](martingale-transport-plans.md)

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Lower semicontinuity of the total cost](../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/lower-semicontinuous-lintegral.md)
- [The set of couplings is closed](../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/is-closed-set-of-is-coupling.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Proof

*Part 1.* Let $\mu$ be the first marginal, $(\pi_x)$ a disintegration, and $m(x) = \int (y - x)\,d\pi_x(y)$, which is $\mu$-integrable. Then $\int \Delta(x)(y - x)\,d\pi = \int \Delta\, m\,d\mu$, and $\pi$ is a martingale plan exactly when $m = 0$ $\mu$-almost everywhere. If $\int \Delta m\,d\mu = 0$ for all bounded continuous $\Delta$, apply this to continuous $\Delta_k \downarrow 1_{[a, b]}$ with values in $[0, 1]$; dominated convergence gives $\int_{[a, b]} m\,d\mu = 0$ for all $a \le b$. The closed intervals form a π-system generating the Borel sets, so the finite signed measure $m\,d\mu$ vanishes and $m = 0$ almost everywhere. The converse is immediate.

*Part 2.* For $\rho \in \mathcal K$, $\rho(|x| > 2b) \le b^{-1} \int (|x| - b)^+\,d\rho \le g(b)/b$, so for martingale plans $\pi_n$ with marginals in $\mathcal K$, $\pi_n(\{|x| > 2b\} \cup \{|y| > 2b\}) \le 2 g(b)/b$: the sequence is tight. By Prokhorov's theorem a subsequence converges weakly to a probability $\pi$, and its marginals, images under continuous projections, converge weakly to the marginals of $\pi$. By lower semicontinuity of $\pi \mapsto \int (|x| - b)^+\,d\pi$, these limit marginals satisfy the same bounds $\int (|x| - b)^+ \le g(b)$, so they have finite first moments. Fix a bounded continuous $\Delta$, let $T_c(z) = \max(-c, \min(c, z))$, $f(x, y) = \Delta(x)(y - x)$ and $f_c(x, y) = \Delta(x)(T_c(y) - T_c(x))$, which is bounded and continuous. Since $|z - T_{2b}(z)| = (|z| - 2b)^+ \le (|z| - b)^+$, $|f - f_{2b}| \le \|\Delta\|_\infty ((|x| - b)^+ + (|y| - b)^+)$, whose integral is at most $2 \|\Delta\|_\infty g(b)$ under every $\pi_n$ and under $\pi$. As $\int f_{2b}\,d\pi_n \to \int f_{2b}\,d\pi$ and $\int f\,d\pi_n = 0$, we get $|\int f\,d\pi| \le 4 \|\Delta\|_\infty g(b)$ for every $b$, so $\int f\,d\pi = 0$, and $\pi$ is a martingale plan by part 1. For fixed $\mu, \nu$, take $\mathcal K = \{\mu, \nu\}$; $\Pi_M(\mu, \nu)$ is then sequentially compact, and closed in the metrizable space of probability measures on $\mathbb R^2$.

If $\rho \preceq_C \bar\rho$, then $\int (|x| - b)^+\,d\rho \le \int (|x| - b)^+\,d\bar\rho$ because $(|x| - b)^+$ is convex, which gives the second example.

## Sources

- M. Beiglböck, P. Henry-Labordère and F. Penkner, "Model-independent bounds for option prices: a mass transport approach", *Finance and Stochastics* 17(3):477–501, 2013, <https://doi.org/10.1007/s00780-013-0205-8>, read from the copy that the first author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file BHLP_05_21.pdf): Lemma 2.3 and Proposition 2.4 (compactness of the set of martingale transport plans with fixed marginals; the sequential statement for marginals varying in a uniformly integrable family is this page's extension of it), and the sufficiency proof of Theorem 2.6 in Beiglböck and Juillet (2016), which applies this to the measures $\Pi_M(\mu_n, \nu)$.
