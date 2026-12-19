# Delattre-Fournier-Hoffmann mean-field limit of Hawkes processes on large networks

Mean-field interacting nonlinear Hawkes processes on large networks satisfy propagation of chaos: each converges to an inhomogeneous Poisson process whose intensity solves a deterministic convolution equation, at rate $N^{-1/2}$.

Let $Z^N_i(dt) = \int_0^\infty \mathbf 1\{u \le \lambda_i(t)\}\, \Pi_i(dt, du)$, $i = 1, \dots, N$, be driven by independent Poisson random measures $\Pi_i$ of unit intensity on $[0,\infty)^2$, with intensities $\lambda_i(t) = f\big(\frac{1}{N} \sum_{j=1}^{N} \int_0^{t-} h(t - s)\, dZ^N_j(s)\big)$, where $f : \mathbb{R} \to [0, \infty)$ is Lipschitz with constant $L$ and $h$ is locally bounded on $[0, \infty)$.

**Theorem (Delattre, Fournier and Hoffmann, 2016).** Under the hypotheses above, for every $T > 0$ there is a coupling with i.i.d. inhomogeneous Poisson processes $\bar Z_i$ of intensity $\bar\lambda$, where $\bar\lambda$ is the unique locally bounded solution of

$$
\bar\lambda(t) = f\Big(\int_0^t h(t - s)\, \bar\lambda(s)\, ds\Big), \qquad \mathbb{E}\Big[\sup_{t \le T} |Z^N_1(t) - \bar Z_1(t)|\Big] \le \frac{C_T}{\sqrt N} ,
$$

and the results extend to interactions on random graphs. In the linear case $f(x) = \mu + x$ with $\mu > 0$ and $h \ge 0$, the limit intensity stays bounded if $\|h\|_{L^1} < 1$ and grows exponentially if $\|h\|_{L^1} > 1$; without immigration ($\mu = 0$) and with empty history the processes stay empty.

## Depends on

None.

## Proof depends on

- [Brémaud–Massoulié stability of nonlinear and inhibitory Hawkes networks](../../neural-coding/spike-train-point-processes/nonlinear-hawkes-inhibitory-stability.md)
- [Exponential interarrivals give a Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process-count.md)
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multivariate Hawkes processes with mean-field interaction and the limit convolution equation.
2. Coupling with i.i.d. Poisson limits and the N^{-1/2} rate via Gronwall-type estimates.
3. Random-graph interactions and the linear stability threshold.

## Sources

- [S. Delattre, N. Fournier and M. Hoffmann, *Hawkes processes on large networks*, Ann. Appl. Probab. 26 (2016), 216-261](https://doi.org/10.1214/14-AAP1089)
