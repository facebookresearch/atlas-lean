# Sign-change renorming bound for an unconditional Schauder basis

**Theorem (Dilworth, Kutzarova, Randrianarivony, Revalski and Zhivkov, Proposition 5.1).** Let $(X,\|\cdot\|)$ be a real Banach space with unconditional Schauder basis $(e_n)_{n\ge 1}$ and unconditional basis constant $K_u$, the uniform bound on the operator norms of coordinate sign changes. For $x=\sum_{n\ge 1}a_ne_n$, set

$$
N(x)=\sup_{(\sigma_n)\in\{-1,1\}^{\mathbb N}}\left\|\sum_{n\ge 1}\sigma_n a_ne_n\right\|.
$$

This is an equivalent norm under which the basis is $1$-unconditional. For an equivalent norm $M$ on $X$ and $s>0$, write

$$
\bar\delta_M(s)=\inf_{M(x)=1}\sup_F\inf_{\substack{y\in F\\M(y)=1}}\bigl(M(x+sy)-1\bigr)
$$

and

$$
\widetilde\delta_M(s)=\inf_{M(x)=1}\sup_F\inf_{\substack{y\in F\\M(y)=1}}\bigl(\max\{M(x+sy),M(x-sy)\}-1\bigr),
$$

where $F$ ranges over the closed linear subspaces of finite codimension in $X$. The asymptotic uniform convexity modulus is $\bar\delta_M$; the midpoint modulus $\widetilde\delta_M$ uses the maximum, not the average. The norm $M$ is asymptotically uniformly convex (AUC) if $\bar\delta_M(s)>0$ for every $s>0$, and asymptotically midpoint uniformly convex (AMUC) if $\widetilde\delta_M(s)>0$ for every $s>0$.

For every $t>0$,

$$
\bar\delta_N(t)\ge \widetilde\delta_{\|\cdot\|}(t/K_u).
$$

In particular, if the original norm is AMUC, then $N$ is AUC.

## Depends on

- [Schauder basis](is-schauder-basis.md)
- [Unit-direction asymptotic moduli of a norm](../forest-segment-spaces/unit-direction-asymptotic-moduli.md)

## Sources

- S. J. Dilworth, D. Kutzarova, N. L. Randrianarivony, J. P. Revalski and N. V. Zhivkov, *Lenses and asymptotic midpoint uniform convexity*, J. Math. Anal. Appl. 436 (2016), 810–821, <https://doi.org/10.1016/j.jmaa.2015.11.061>. In the [authors’ manuscript](https://denka.web.illinois.edu/AMUC_els4.pdf), see Definition 2.2 (p. 5), the one-sided modulus in §2 (p. 6), and Proposition 5.1 and its proof in §5 (pp. 14–15).
