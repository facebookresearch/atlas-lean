# An expected tree-length bound on one-site spectrum divergence

Let $n\ge2$ be an integer. For each history $\rho\in\{\eta,\zeta\}$, use the neutral variable-size Kingman coalescent with $n$ lineages at time zero and pairwise merger rate $1/\rho(t)$ at time $t\ge0$ before sampling. Assume each size history is positive and measurable, its reciprocal is locally integrable with infinite integral on $[0,\infty)$, and its expected total tree length below the most recent common ancestor is finite. Write $L_n(\rho)=\sum_{k=2}^n k\,\mathbb E_\rho[T_{n,k}]$, where $T_{n,k}$ is the time spent with $k$ lineages. Under the neutral infinite-sites mutation model, let $\xi_{n,b}(\rho)$ be the probability of exactly $b$ derived copies conditional on a site segregating, for $1\le b<n$. This is the expected total length of branches subtending exactly $b$ leaves divided by $L_n(\rho)$. Suppose there is a real $t_c\ge0$ such that $\eta(t)=\zeta(t)$ for all $0\le t<t_c$, and $\eta(u)\le\zeta(v)$ for all $u,v\ge t_c$. Then, using the natural logarithm,

$$
\sum_{b=1}^{n-1}\xi_{n,b}(\eta)\log\frac{\xi_{n,b}(\eta)}{\xi_{n,b}(\zeta)}\le \frac{L_n(\zeta)-L_n(\eta)}{L_n(\eta)}.
$$

## Depends on

- [Expected epoch lengths and first-coalescence means](epoch-lengths-first-coalescence-means.md)

## Proof depends on

None.

## Sources

- J. Terhorst and Y. S. Song, Fundamental limits on the accuracy of demographic inference based on the sample frequency spectrum, Proc. Natl. Acad. Sci. USA 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112, arXiv:1505.04228v1, §2, equations (2)–(3); §3.1, Theorem 1, equation (6); §5, proof of Theorem 1, preprint pp. 10–11.
