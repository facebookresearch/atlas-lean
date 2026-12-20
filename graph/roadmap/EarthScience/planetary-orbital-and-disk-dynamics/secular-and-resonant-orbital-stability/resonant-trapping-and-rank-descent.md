# Resonant trapping and descent to a lower rank

Take the steep analytic data $H=h+\varepsilon f$ with $F=|f|_{U;r,s}>0$. Use the [extended blocks](extended-block-separation.md) with exponents $a=(2n\alpha_1\cdots\alpha_{n-2})^{-1}$ and $b=a/\alpha_{n-1}$. One can choose the constants of the block construction together with $T,c>0$ so that the following holds whenever $0<\varepsilon<\varepsilon_0$. Set

$$
R=2R_0\varepsilon^b,\qquad \rho=R/(2n),\qquad
T_* = T\varepsilon^{-1/2}\exp(c\varepsilon^{-a}).
$$

For any ball $B=B(I_0,R)\subset U$, consider a trajectory of Hamilton's equations starting at action $J$ in that ball and any angle. The following alternatives apply in either direction of time:

- If $J\in B_0\cap B^{-\rho}$, the displacement from $J$ is at most $\rho$ up to time $T_*$.
- If $J\in B_\Lambda\cap B^{-(j+1)\rho}$ for a lattice of rank $1\le j<n$, the displacement stays at most $\rho$ until the earlier of time $T_*$ and the first exit from $E_\Lambda$. If exit occurs before $T_*$, the exit action belongs to $B_i\cap B^{-j\rho}$ for some $0\le i<j$.

## Depends on

- [Analytic action–angle data](analytic-action-angle-data.md), including the notation for interior margins.
- [Covering an action ball by resonant blocks](resonant-block-cover.md)
- [Extended blocks](extended-block-separation.md)

## Proof depends on

- [Confinement in a fast drift plane](fast-drift-plane-confinement.md)
- [Separation from other zones of the same rank](extended-block-separation.md)
- [Normal form on an extended block](extended-block-normal-form.md)
- [Cauchy derivative estimate](../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-fderiv-le-of-forall-mem-closed-ball.md) for the remainder.

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1#page=21), [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x). See §§1.C–2.2, (6)–(20), (32), (36), (42)–(43), for the scales and sets; §2.3, Lemmas 2.1–2.3, for confinement, divisor bounds and separation; §3, Lemma 3.1, pp. 21–23, especially (88)–(89), and §4, cases (a), (b1), (b2), pp. 23–24, for the common time and distance bounds.
