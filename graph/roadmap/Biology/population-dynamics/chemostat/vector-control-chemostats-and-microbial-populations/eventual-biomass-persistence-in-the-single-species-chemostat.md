# Eventual biomass persistence in the single-species chemostat

**Lemma (Rapaport and Veruete, Section 3.2, Lemma 1(3), $N=1$).** Let $D>0$ be the removal rate and $S_{\rm in}>0$ the feed substrate concentration. Let $\mu:[0,\infty)\to[0,\infty)$ be a strictly increasing $C^1$ growth rate with $\mu(0)=0$. Assume there is a break-even concentration $\lambda<S_{\rm in}$, so that $\mu(\lambda)=D$.

Let $(s(t),x(t))$ be a nonnegative solution on $[0,\infty)$, with $s(t)$ the substrate concentration and $x(t)$ the biomass concentration, of the unit-yield system

$$
\dot s=D(S_{\rm in}-s)-\mu(s)x,\qquad \dot x=(\mu(s)-D)x.
$$

If $x(0)>0$, then there exist $c>0$ and $T\ge 0$ such that $x(t)\ge c$ for all $t\ge T$.

## Depends on

- [Single-species chemostat with unit yield](../single-species-chemostat-with-unit-yield.md)
- [Single-species chemostat break-even concentration](../single-species-chemostat-break-even-concentration.md)

## Proof depends on

- [Chemostat: the total substrate equivalent relaxes to the feed](../chemostat-total-substrate-reduction.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, <https://doi.org/10.3934/dcdsb.2018314>; arXiv:1711.06928v2, <https://arxiv.org/abs/1711.06928v2>. Section 2, system (1), Assumption 1 and Definition 1 (p. 3); Section 3.2, Lemma 1(3) (p. 4; proof pp. 5–6), with $N=1$.
