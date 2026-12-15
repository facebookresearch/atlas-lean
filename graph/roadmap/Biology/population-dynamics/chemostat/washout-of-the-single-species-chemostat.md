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

- [Chemostat: the total substrate equivalent relaxes to the feed](chemostat-total-substrate-reduction.md)

## Expansion

- Prove that solutions of the single-species chemostat with unit yield exist globally for $t \ge 0$ for every strictly increasing $C^1$ growth rate $\mu$ with $\mu(0)=0$ (used without proof in Rapaport and Veruete 2019, Section 2, system (1), and Section 3, Lemma 1).
- Prove that solutions of the single-species chemostat with unit yield starting from $s(0) \ge 0$ and $x(0) \ge 0$ remain nonnegative for all $t \ge 0$ (used without proof in Rapaport and Veruete 2019, Section 2, system (1), and Section 3, Lemma 1).

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, <https://doi.org/10.3934/dcdsb.2018314>; open version: arXiv:1711.06928v2, <https://arxiv.org/abs/1711.06928v2>. Section 3, Lemma 1(1)–(2) with $N=1$; Section 2, system (1), Assumption 1 and Definition 1.
