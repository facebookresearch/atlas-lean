# Negative biomass derivative above a washout threshold

**Lemma (Rapaport and Veruete, Section 3.2, proof of Lemma 1(2), single-species case).** Let $(s(t),x(t))$ be a nonnegative solution for $t\ge 0$ of the single-species chemostat with unit yield, where $s(t)$ is the substrate concentration and $x(t)$ is the biomass concentration. Let $D>0$ be the removal rate, let $S_{\rm in}>0$ be the input substrate concentration, and let the growth rate $\mu$ be strictly increasing and $C^1$ on $[0,\infty)$ with $\mu(0)=0$. Let $\lambda$ be the solution of $\mu(\lambda)=D$ if it exists, and set $\lambda=\infty$ otherwise.

If $\lambda\ge S_{\rm in}$, then for every $0<\varepsilon<S_{\rm in}$ there is a time $T>0$ such that, whenever $t>T$ and $x(t)\ge\varepsilon$,

$$
\dot x(t)\le -\varepsilon\bigl(D-\mu(S_{\rm in}-\varepsilon/2)\bigr)<0.
$$

## Depends on

- [Single-species chemostat with unit yield](../single-species-chemostat-with-unit-yield.md)
- [Single-species chemostat break-even concentration](../single-species-chemostat-break-even-concentration.md)

## Proof depends on

- [Chemostat: the total substrate equivalent relaxes to the feed](../chemostat-total-substrate-reduction.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, <https://doi.org/10.3934/dcdsb.2018314>; open version: <https://arxiv.org/abs/1711.06928v2>. In the open version, see Section 2, system (1), Assumption 1 and Definition 1 (p. 3), and Section 3.2, proof of Lemma 1(2) (p. 5), with $N=1$.
