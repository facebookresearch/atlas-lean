# Posterior law of a critical branching time of origin

Fix $p>0$, $N>p$, an integer $n\ge1$, and an integer $0\le i<n$. Give the rescaled time of origin the possibly improper prior density $g_i(t)=t^{-i}$ on $(0,\infty)$; $i=0$ is the uniform prior and $i=1$ is the log-uniform prior. At origin $t$, use the [fixed-origin birth–death sampling experiment](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md).

Let $L_n(t)$ be the probability of exactly $n$ sampled individuals in the unconditioned experiment at origin $t$. The conditional law $P^{(i)}_n$ is the Bayesian mixture obtained by normalizing $P^t_n(A)L_n(t)t^{-i}\,dt$. Let $T_{\mathrm{or}}$ be its time of origin.

**Proposition 2.6 (preprint).** The posterior origin density is

$$h^{(i)}_n(t)=p\,n\binom{n-1}{i}\frac{(pt)^{n-i-1}}{(1+pt)^{n+1}}\,\mathbf 1_{(0,\infty)}(t).$$

Equivalently, for measurable genealogy events $A$ and Borel origin sets $B$,

$$P^{(i)}_n\big(A,\,T_{\mathrm{or}}\in B\big)=\int_B P^t_n(A)h^{(i)}_n(t)\,dt.$$

Thus the genealogy law alone is the mixture $\int_0^\infty P^t_n(\cdot)h^{(i)}_n(t)\,dt$. The admissible range $i<n$ is part of the statement, including the case $n=1,i=0$.

## Depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)

## Proof depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)

## Expansion

The source's fixed-origin calculation gives $L_n(t)=\frac{p}{N}\frac{(pt)^{n-1}}{(1+pt)^{n+1}}$ (Equation 2 and the following survival calculation). Normalize this likelihood against $t^{-i}$; the positive constant involving $N$ cancels. The beta integral in the appendix gives the displayed posterior density.

## Sources

- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>. The numbering used here is that of this preprint.
- Published article: C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
