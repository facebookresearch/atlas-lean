# Sobolev trace theorem on bounded C¹ domains

Although the boundary of a domain has $n$-dimensional Lebesgue measure zero, every $W^{1,p}(U)$ function on a bounded $C^1$ domain has a well-defined $L^p(\partial U)$ boundary trace.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set with $C^1$ boundary, endowed with $(n-1)$-dimensional Hausdorff surface measure on $\partial U$, and let $1 \le p < \infty$. There exists a unique bounded linear trace operator

$$
T : W^{1,p}(U) \to L^p(\partial U)
$$

and a constant $C = C(p, U) > 0$ such that:

1. $Tu = u|_{\partial U}$ whenever $u \in W^{1,p}(U) \cap C(\overline{U})$;
2. for every $u \in W^{1,p}(U)$,

$$
\|Tu\|_{L^p(\partial U)} \le C \|u\|_{W^{1,p}(U)}.
$$

The proof flattens the $C^1$ boundary locally, integrates $\partial_{x_n}(|u|^p \zeta)$ over the upper half-space via the fundamental theorem of calculus to obtain $\|u\|_{L^p(\partial U)} \le C \|u\|_{W^{1,p}(U)}$ for $u \in C^\infty(\overline{U})$, and extends continuously by density of $C^\infty(\overline{U})$ in $W^{1,p}(U)$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Global approximation by functions smooth up to the boundary on C¹ domains](global-smooth-approximation-up-to-boundary.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.5, Theorem 1 (Trace theorem), pp. 272–274.
