# Uniqueness of the single-species chemostat break-even concentration

Let $\mu:[0,\infty)\to\mathbb R$ satisfy the [growth-function hypotheses of the single-species chemostat with unit yield](single-species-chemostat-with-unit-yield.md). For every removal rate $D>0$, the equation

$$
\mu(s)=D,\qquad s\in[0,\infty),
$$

has at most one solution in $[0,\infty)$.

## Depends on

- [Single-species chemostat with unit yield](single-species-chemostat-with-unit-yield.md)

## Proof depends on

- Strict monotonicity of $\mu$ ($s<s'$ implies $\mu(s)<\mu(s')$), which makes $\mu$ injective on $[0,\infty)$ so $\mu(s)=D$ has at most one solution.

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, <https://doi.org/10.3934/dcdsb.2018314>; open version: arXiv:1711.06928v2, <https://arxiv.org/abs/1711.06928v2>. Section 2, Assumption 1 and Definition 1, with $N=1$.
