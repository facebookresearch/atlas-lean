# Washout of the single-species chemostat

Consider the [single-species chemostat with unit yield](single-species-chemostat-with-unit-yield.md), with removal rate $D>0$, input substrate concentration $S_{\rm in}>0$, and strictly increasing $C^1$ growth rate $\mu$ with $\mu(0)=0$. Let $\lambda\in[0,\infty]$ be its [break-even concentration](single-species-chemostat-break-even-concentration.md).

If $\lambda\ge S_{\rm in}$, then for every nonnegative initial condition $s(0)\ge0$, $x(0)\ge0$, the solution $(s(t),x(t))$ satisfies

$$
\lim_{t\to\infty}(s(t),x(t))=(S_{\rm in},0).
$$

The hypothesis includes both $\lambda=S_{\rm in}$ and $\lambda=\infty$, and the initial condition includes $x(0)=0$.

## Depends on

- [Single-species chemostat with unit yield](single-species-chemostat-with-unit-yield.md)
- [Single-species chemostat break-even concentration](single-species-chemostat-break-even-concentration.md)

## Proof depends on

- [Chemostat: the total substrate equivalent relaxes to the feed](chemostat-total-substrate-reduction.md) (giving $s(t)+x(t)\to S_{\rm in}$ at unit yield $y=1$, Lemma 1(1) of the source with $N=1$).
- Rapaport and Veruete, Section 3, Lemma 1(2), with $N=1$: the species density satisfies $x(t)\to 0$ when $\lambda\ge S_{\rm in}$.

## Expansion

- Global forward existence and nonnegativity of solutions for general strictly increasing $C^1$ growth rates $\mu$ with $\mu(0)=0$ ([Forward invariance and global existence](chemostat-invariance-and-global-existence.md) treats the Monod rate).
- Proof steps of Rapaport and Veruete, Section 3, Lemma 1(2), with $N=1$, and the step combining $x(t)\to 0$ with $s(t)+x(t)\to S_{\rm in}$ to obtain $s(t)\to S_{\rm in}$.

## Related results

- [Washout is a steady state](vector-field-washout.md)
- [Convergence to the positive equilibrium of the single-species chemostat](convergence-of-the-single-species-chemostat.md)
- [Global dynamics of the single-species chemostat](global-dynamics-of-the-single-species-chemostat.md)
- [Chemostat equilibria and the washout threshold](chemostat-equilibria-and-washout.md)
- [Exponential attraction to chemostat washout above the critical dilution rate](exponential-attraction-to-chemostat-washout.md)
- [Unconditional exponential stability of chemostat washout](unconditional-exponential-stability-of-chemostat-washout.md)
- [Competitive exclusion in the chemostat](competitive-exclusion-in-the-chemostat.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, <https://doi.org/10.3934/dcdsb.2018314>; open version: arXiv:1711.06928v2, <https://arxiv.org/abs/1711.06928v2>. Section 3, Lemma 1(1)–(2) with $N=1$; Section 2, system (1), Assumption 1 and Definition 1.
