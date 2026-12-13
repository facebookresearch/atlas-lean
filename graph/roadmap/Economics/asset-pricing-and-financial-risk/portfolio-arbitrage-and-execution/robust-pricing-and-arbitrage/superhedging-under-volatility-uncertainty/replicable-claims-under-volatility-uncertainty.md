# Replicable claims under volatility uncertainty

In the [volatility uncertainty setting](volatility-uncertainty-and-stability-under-pasting.md), under the standing assumption, call $X \in \mathcal H$ *replicable* if there are $x \in \mathbb R$ and an $\mathbb F$-predictable $H$ with $\int_0^T |H_s|^2\,d\langle B\rangle_s < \infty$ quasi surely such that, for every $P \in \mathcal P$, $X = x + \int_0^T H_t\,dB_t$ $P$-almost surely and $\int H\,dB$ is an $(\mathbb F, P)$-martingale. If $X$ and $-X$ belong to $\mathcal H$, then $X$ is replicable if and only if $E_P[X]$ takes the same value for all $P \in \mathcal P$.

## Depends on

- [Volatility uncertainty and stability under pasting](volatility-uncertainty-and-stability-under-pasting.md)

## Proof depends on

- [Superhedging decomposition under volatility uncertainty](superhedging-decomposition-under-volatility-uncertainty.md)

## Proof route

Taking expectations in the replication identity gives a constant expectation $x$. Conversely, if $E_P[X] = x$ for all $P$, then $\mathcal E_0(X) \le x$ and $\mathcal E_0(-X) \le -x$, so the superhedging decompositions of $X$ and $-X$ give $X \le x + \int Z^X\,dB$ and $-X \le -x + \int Z^{-X}\,dB$ under each $P$. Adding them, the sum of two supermartingale integrals is nonnegative at $T$ with nonpositive expectation, so $\int Z^{-X}\,dB = -\int Z^X\,dB$ and $X = x + \int Z^X\,dB$; the integral has constant expectation and is a supermartingale, hence a martingale.

## Sources

- M. Nutz and H. M. Soner, "Superhedging and dynamic risk measures under volatility uncertainty", *SIAM Journal on Control and Optimization* 50(4):2065–2089, 2012, <https://doi.org/10.1137/100814925>, read from arXiv:1011.2958v2, whose arXiv comment states that it is forthcoming in the journal: Section 4.4, Definition 4.18 and Proposition 4.19 ((ii)⇔(iii)) with its proof.
