# The ∞-Wasserstein distance under an independent shift and a scaling

Let $d_\infty$ be the $\infty$-Wasserstein distance between probability distributions on $\mathbb{R}$, as on the [maximal $\infty$-Wasserstein distance](maximal-infinity-wasserstein-distance.md) page. Let $a \in \mathbb{R}$, let $S_a(t) = a t$, and let $\rho$, $\nu$ and $\mu$ be [probability distributions](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb{R}$. Then, with $(S_a)_\#$ the [law](../../../../../Probability/foundations/probability-measures/probability-measure-map.md) of the scaled variable and $*$ the [convolution](../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md),

$$d_\infty\bigl((S_a)_\# \nu, (S_a)_\# \mu\bigr) \le \lvert a \rvert \, d_\infty(\nu, \mu) \qquad \text{and} \qquad d_\infty(\rho * \nu, \rho * \mu) \le d_\infty(\nu, \mu),$$

inequalities in $[0, \infty]$, with $0 \cdot \infty = 0$.

## Remarks

*The source.* Bellemare, Dabney and Munos (Section 3.2, p. 451) extend $d_p$ to random variables through their distribution functions, setting $d_p(U, V) := d_p(F_U, F_V)$ when $U$ and $V$ have c.d.f.s $F_U$ and $F_V$. For a scalar $a$ and a random variable $A$ independent of $U$ and $V$, they then list two properties of the metric, scaling, $d_p(aU, aV) \le |a| d_p(U, V)$ (P1), and translation by an independent variable, $d_p(A + U, A + V) \le d_p(U, V)$ (P2). Their $L_p$ norms cover every $1 \le p \le \infty$ (Section 3.1, p. 451).

## Depends on

- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Convolution of probability measures](../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md)

## Proof depends on

- [Maximal ∞-Wasserstein distance](maximal-infinity-wasserstein-distance.md)

## Sources

- M. G. Bellemare, W. Dabney, R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, pp. 449–458: Sections 3.1–3.2, properties (P1) and (P2) (p. 451).
