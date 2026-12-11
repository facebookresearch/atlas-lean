# Persistence probability of the random replicator polynomial

**Setting.** In a $d$-player two-strategy evolutionary game with random payoffs, the internal equilibria of the replicator dynamics correspond, after the change of variables $y=x/(1-x)$ for the frequency $x\in(0,1)$, to the positive roots of the random polynomial

$$f_n(y)=\sum_{i=0}^{n}\binom ni a_i\,y^i ,\qquad n=d-1,$$

where $a_i$ is the payoff difference between the two strategies when $i$ of the $n$ co-players use the first one. Assume the $a_i$ are i.i.d. standard normal. The *persistence probability* is $\mathbb P\bigl(f_n(y)>0\ \forall y\in(0,\infty)\bigr)$; by symmetry of the coefficients, the probability that the game has no internal equilibrium is twice this.

**Theorem.** With $b$ the persistence exponent of the centered stationary Gaussian process $Z$ with correlation $\mathbb E[Z_0Z_t]=e^{-t^2/4}$ and almost surely continuous sample paths,

$$b=-\lim_{T\to\infty}\frac1T\log\mathbb P\Bigl(\inf_{0\le t\le T}Z(t)>0\Bigr),$$

one has

$$\lim_{n\to\infty}\frac{\log\mathbb P\bigl(f_n(y)>0\ \forall y>0\bigr)}{\pi\sqrt n}=-b .$$

So the probability that a random $d$-player two-strategy game has no internal equilibrium decays like $\exp(-(b+o(1))\pi\sqrt{d})$: subexponentially in the number of players.

## Remarks

The source's claims beyond the statement above. "The idea of the proof is as follows. We first show that the contributions to the persistence exponent of intervals $(0, n^{-1/6})$ and $(n^{1/6}, \infty)$ are negligible. We then apply the method of [DM15] to prove that the main contribution from the interval $(n^{-1/6}, n^{1/6})$ can be calculated approximately from that of a centered stationary Gaussian process with autocorrelation function $R(t) = e^{-t^2/4}$." (arXiv:1804.05908v2, Section 1.2.)

## Sources

- Van Hao Can, Manh Hong Duong, Viet Hung Pham, "Persistence probability of a random polynomial arising from evolutionary game theory", Journal of Applied Probability 56 (2019), 870–890, <https://doi.org/10.1017/jpr.2019.50>. Published version of arXiv:1804.05908, cited next; locators there refer to the arXiv version.
- V. H. Can, M. H. Duong, V. H. Pham, "Persistence probability of a random polynomial arising from evolutionary game theory", arXiv:1804.05908 (2018), Theorem 1.1, Lemmas 2.1, 2.3 and 2.4, Remark 2.2 and Propositions 3.1–3.2. <https://doi.org/10.48550/arXiv.1804.05908>
