# Poincaré–Wirtinger inequality on bounded connected C¹ domains

On a bounded connected $C^1$ domain, the $L^p$ deviation of a Sobolev function from its spatial average is bounded by a constant multiple of the $L^p$ norm of its weak gradient.

Let $U \subseteq \mathbb{R}^n$ be a bounded, connected, open set with $C^1$ boundary, and let $1 \le p \le \infty$. Denote the spatial mean of $u \in W^{1,p}(U)$ by

$$
(u)_U = \frac{1}{|U|} \int_U u(x)\,dx.
$$

Then there exists a constant $C = C(n, p, U) > 0$ such that for every $u \in W^{1,p}(U)$,

$$
\|u - (u)_U\|_{L^p(U)} \le C \|Du\|_{L^p(U)}.
$$

Connectedness is essential: if $U = U_1 \sqcup U_2$ has two disjoint nonempty open components, the locally constant function taking value $|U_2|$ on $U_1$ and $-|U_1|$ on $U_2$ has $Du = 0$ and $(u)_U = 0$ yet $u \ne 0$. For $1 \le p < \infty$, the proof argues by contradiction using Rellich–Kondrachov compactness to extract a $W^{1,p}$-weak / $L^p$-strong limit $u$ with $Du = 0$, $(u)_U = 0$, and $\|u\|_{L^p(U)} = 1$, contradicting constancy on connected $U$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Spatial mean](../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](rellich-kondrachov-compactness-on-domains.md)
- [Completeness of Sobolev spaces on open domains](completeness-of-sobolev-spaces-on-domains.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.8.1, Theorem 1 (Poincaré's inequality), pp. 290–291.
