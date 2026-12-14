# Convergence to the positive equilibrium of the single-species chemostat

Consider the [single-species chemostat with unit yield](single-species-chemostat-with-unit-yield.md), with removal rate $D>0$, input substrate concentration $S_{\rm in}>0$, and strictly increasing $C^1$ growth rate $\mu$ with $\mu(0)=0$. Let $\lambda\in[0,\infty]$ be its [break-even concentration](single-species-chemostat-break-even-concentration.md).

If $\lambda<S_{\rm in}$, then for every nonnegative initial condition with $s(0)\ge0$ and $x(0)>0$, the solution $(s(t),x(t))$ converges to the positive equilibrium:

$$
\lim_{t\to\infty}(s(t),x(t))=(\lambda,S_{\rm in}-\lambda).
$$

The initial condition excludes $x(0)=0$.

## Depends on

- [Single-species chemostat with unit yield](single-species-chemostat-with-unit-yield.md)
- [Single-species chemostat break-even concentration](single-species-chemostat-break-even-concentration.md)

## Proof depends on

- [Chemostat: the total substrate equivalent relaxes to the feed](chemostat-total-substrate-reduction.md) (at unit yield $y=1$).
- Rapaport and Veruete, Section 2, Proposition 1, specialized to $N=1$.

## Expansion

- Global forward existence and nonnegativity of solutions for general strictly increasing $C^1$ growth rates $\mu$ with $\mu(0)=0$.
- Proof steps of Rapaport and Veruete, Section 2, Proposition 1, in the one-species case $N=1$ (including which parts of Section 3, Lemma 1, that proof uses).

## Related results

- [Washout of the single-species chemostat](washout-of-the-single-species-chemostat.md)
- [Global dynamics of the single-species chemostat](global-dynamics-of-the-single-species-chemostat.md)
- [Global convergence of the chemostat](global-convergence-of-the-chemostat.md)
- [Competitive exclusion in the chemostat](competitive-exclusion-in-the-chemostat.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, <https://doi.org/10.3934/dcdsb.2018314>; open version: arXiv:1711.06928v2, <https://arxiv.org/abs/1711.06928v2>. Section 2, system (1), Assumption 1, Definition 1 and Proposition 1, with $N=1$.
