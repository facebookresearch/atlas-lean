# Tilted path measure on a canonical space

Let $E$ be a compact metric space, such as $[0, 1]$ or a simplex, and let $Q_x$, $x \in E$, be laws on $C([0, \infty), E)$, measurable in $x$, under which the coordinate process solves the [martingale problem](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md) for an operator $L$ started at $x$; for instance the [laws of a continuous modification](law-of-a-continuous-modification-on-c-0-infinity.md). Let $g \in \mathcal D(L)$ with $g \ge c > 0$, let $Z_t = \frac{g(X_t)}{g(X_0)} \exp\bigl(-\int_0^t \frac{Lg}{g}(X_s)\, ds\bigr)$ be the [exponential martingale](../../../../../Probability/markov-chains/martingale-problems/exponential-martingale-for-positive-test-functio.md), and let $(\mathcal F_t)$ be the canonical filtration. Then the measures $Z_t \cdot Q_x$ on $\mathcal F_t$, $t \ge 0$, are consistent and extend to a unique probability measure $Q^g_x$ on the canonical $\sigma$-field with $Q^g_x|_{\mathcal F_t} = Z_t \cdot Q_x$ for every $t$, and $x \mapsto Q^g_x(A)$ is measurable. If $g$ is constant, $Q^g_x = Q_x$.

Here $X_t(\omega)=\omega(t)$ and $\mathcal F_t=\sigma(X_s:0\le s\le t)$, without completion.
Measurability in $x$ refers to the Borel $\sigma$-field on $E$, for every event
$A\in\mathcal F=\sigma(\bigcup_{t\ge0}\mathcal F_t)$. At each finite horizon the notation means

$$
(Z_t\cdot Q_x)(A)=\int_A Z_t\,dQ_x \qquad (A\in\mathcal F_t).
$$

## Depends on

- [Markov kernels](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md): probability laws indexed measurably by the starting point.
- [Measures with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): the weighted law on $\mathcal F_t$.
- [Exponential martingale for positive test functions in a martingale problem](../../../../../Probability/markov-chains/martingale-problems/exponential-martingale-for-positive-test-functio.md)
- [Martingale problems](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md): the operator convention with $g$ and $Lg$ bounded and Borel measurable.

## Proof depends on

- [Law of a continuous modification](law-of-a-continuous-modification-on-c-0-infinity.md): the path kernel in the example.
- [Martingales indexed by a preordered set](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md): adaptedness and the conditional expectation identity for $Z_s$ and $Z_t$ when $s\le t$.
- [Integrals of conditional expectations](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): preservation of integrals over events in $\mathcal F_s$ under conditioning on $\mathcal F_s$.
- [Extension of consistent measures on continuous path space](../../../../../Probability/foundations/consistent-measures-on-continuous-path-space.md): existence and uniqueness on $\mathcal F$.
- [Reweighting an s-finite kernel](../../../../../Probability/kernels/a-kernel-weighted-by-a-density/mass-under-reweighting-of-an-s-finite-kernel.md): measurable event masses at fixed $t$ for the weight $(x,\omega)\mapsto Z_t(\omega)$.
- [Dynkin’s π–λ theorem](../../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md): extension of measurability in $x$ from $\bigcup_{t\ge0}\mathcal F_t$ to $\mathcal F$.
- [Pythagorean identity for martingale increments](../../../../../Probability/martingales/square-integrable-martingales/integral-sub-sq-eq.md): second moments of the compensated constant test on a discrete time grid.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 4, Section 3 (change of measure), <https://doi.org/10.1002/9780470316658> (not read; unverified)
