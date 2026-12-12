# Trace characterization of W^{1,p}_0(U)

On a bounded $C^1$ domain, membership in the zero-boundary Sobolev space $W^{1,p}_0(U)$ is equivalent to vanishing of the boundary trace.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set with $C^1$ boundary, let $1 \le p < \infty$, and let $T : W^{1,p}(U) \to L^p(\partial U)$ be the Sobolev trace operator. Then for every $u \in W^{1,p}(U)$,

$$
u \in W^{1,p}_0(U) \iff Tu = 0 \text{ almost everywhere on } \partial U.
$$

Necessity follows directly from continuity of $T$ and $T\varphi = 0$ for $\varphi \in C_c^\infty(U)$. Sufficiency flattens the $C^1$ boundary locally, approximates $u$ by smooth functions vanishing on the flat boundary, estimates the boundary layer via Hardy's inequality for $p > 1$ and, at $p = 1$, by integrating the normal derivative over the shrinking layer, cuts off near the boundary, and mollifies away from $\partial U$.

## Depends on

- [Sobolev trace theorem on bounded C¹ domains](sobolev-trace-theorem.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](zero-boundary-sobolev-space-wkp0.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Sobolev trace theorem on bounded C¹ domains](sobolev-trace-theorem.md)
- [Local smooth approximation of Sobolev functions by mollification](friedrichs-mollifier-sobolev-approximation.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.5, Theorem 2 (Trace-zero functions in $W^{1,p}$), pp. 274–276.
