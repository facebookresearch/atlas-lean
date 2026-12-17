# Vague convergence of infinite-origin mean measures

Fix $\alpha>0$. For each integer $n\ge2$, take sampling parameter $p=n/\alpha$ and tree rate $N_n>p$. Under the infinite-origin law $P_n^{(\infty)}$ for a sample of size $n$, let $H_{n,k}$ be the depth between consecutive sampled individuals $k$ and $k+1$ in planar order, for $1\le k<n$. On $E=[0,1]\times(0,\infty]$, the mean measure $\mu_n$ of $\sum_{k=1}^{n-1}\delta_{(k/n,H_{n,k})}$ is

$$\mu_n(dl,dx)=\sum_{k=1}^{n-1}\delta_{k/n}(dl)\,\frac{n/\alpha}{(1+nx/\alpha)^2}\,dx\qquad(0<x<\infty),$$

where $\delta_z$ is unit mass at $z$. These mean measures converge vaguely to the measure with density $\alpha x^{-2}$ with respect to $dl\,dx$ on $(0,1)\times(0,\infty)$. All measures give zero mass to the horizontal endpoints and to infinite depth. Here vague convergence means convergence of integrals against continuous, compactly supported functions on $E$.

## Depends on

- [Coalescent point process of a sample from a critical birth–death tree](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Node depths with an infinite time of origin](node-depth-law-with-infinite-time-of-origin.md)

## Proof depends on

None.

## Sources

- C. Delaporte, G. Achaz and A. Lambert, "Mutational pattern of a sample from a critical branching population", Journal of Mathematical Biology 73 (2016), 627–664, doi:10.1007/s00285-015-0964-2; arXiv:1407.7720v1, Section 4.2, mean-measure calculation in the proof of Theorem 4.1(a).
