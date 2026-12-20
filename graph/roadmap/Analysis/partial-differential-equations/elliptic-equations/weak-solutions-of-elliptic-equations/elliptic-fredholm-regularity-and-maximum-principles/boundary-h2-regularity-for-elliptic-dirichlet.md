# Boundary H² regularity for divergence-form elliptic Dirichlet problems

On a bounded $C^2$ domain with $C^1$ principal coefficients and $L^2$ forcing, every $H^1_0(U)$ weak solution of a uniformly elliptic Dirichlet problem belongs globally to $H^2(U)$ with an a priori norm bound.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set with $C^2$ boundary. Assume $a^{ij} = a^{ji} \in C^1(\overline{U})$, $b^i, c \in L^\infty(U)$, uniform ellipticity $\sum_{i,j} a^{ij}(x)\xi_i\xi_j \ge \theta |\xi|^2$ on $U$ for some $\theta > 0$, and $f \in L^2(U)$. If $u \in H^1_0(U)$ is a weak solution of $Lu = f$ in $U$, then $u \in H^2(U)$ and there exists $C = C(U, \theta, a^{ij}, b^i, c) > 0$ such that

$$
\|u\|_{H^2(U)} \le C \bigl(\|f\|_{L^2(U)} + \|u\|_{L^2(U)}\bigr).
$$

If furthermore $u$ is the unique weak solution (for instance when $L$ is coercive on $H^1_0(U)$), the $\|u\|_{L^2(U)}$ term on the right-hand side is absorbed and $\|u\|_{H^2(U)} \le C' \|f\|_{L^2(U)}$. The proof straightens $\partial U$ by $C^2$ diffeomorphisms, applies tangential difference quotients to bound $\partial_k \partial_i u$ for $(i, k) \ne (n, n)$, recovers $\partial_n^2 u$ directly from the PDE using $a^{nn} \ge \theta > 0$, and combines with interior $H^2$ regularity via a partition of unity.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Interior $H^2$ regularity](../interior-h2-regularity.md)
- [Poincaré inequality on W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../../../distributions/test-function-partition-of-unity.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.3.2, Theorem 4 (Boundary $H^2$-regularity), pp. 334–341.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 8.4, Theorem 8.12, p. 186.
