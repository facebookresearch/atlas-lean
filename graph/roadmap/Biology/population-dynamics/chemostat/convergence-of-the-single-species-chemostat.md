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

- [Chemostat: the total substrate equivalent relaxes to the feed](chemostat-total-substrate-reduction.md)
- [Eventual biomass persistence in the single-species chemostat](vector-control-chemostats-and-microbial-populations/eventual-biomass-persistence-in-the-single-species-chemostat.md)

## Expansion

The biomass persistence lemma supplies an eventual positive lower bound for $x(t)$. Extend the [forward-invariance and global-existence argument for Monod kinetics](chemostat-invariance-and-global-existence.md) to the stated class of strictly increasing $C^1$ growth functions with $\mu(0)=0$, then use the biomass bound and the total-substrate limit to prove that $s(t)$ converges to $\lambda$.

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, <https://doi.org/10.3934/dcdsb.2018314>; open version: arXiv:1711.06928v2, <https://arxiv.org/abs/1711.06928v2>. Section 2, system (1), Assumption 1, Definition 1 and Proposition 1, with $N=1$.
