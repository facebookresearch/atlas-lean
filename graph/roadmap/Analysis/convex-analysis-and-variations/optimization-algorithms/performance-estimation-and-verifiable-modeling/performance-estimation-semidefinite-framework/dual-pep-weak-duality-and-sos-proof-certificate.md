# Dual PEP feasibility yields a finite sum-of-squares proof certificate

Every feasible solution $(\lambda, \tau)$ of the dual PEP semidefinite program (D-PEP) produces a finite sum-of-squares algebraic identity proving the worst-case bound $\mathcal{P} \le \tau D$ in every real Hilbert space $H$, independently of dimension.

Let $(\lambda, \tau)$ be feasible for (D-PEP) with initial bound $\mathcal{I}(G, F) \le D$ ($D > 0$), so $\lambda_{ij} \ge 0$, $\tau \ge 0$, $\tau b - c + \sum_{i \neq j} \lambda_{ij} a_{ij} = 0$, and $S(\lambda, \tau) = \tau B - C + \sum_{i \neq j} \lambda_{ij} A_{ij} \succeq 0$. Let $S(\lambda, \tau) = \sum_{r=1}^{k} v_r v_r^\top$ ($v_r \in \mathbb{R}^{N+2}$, $k = \operatorname{rank}(S(\lambda, \tau)) \le N + 2$) be any symmetric rank-one decomposition of $S(\lambda, \tau)$. Then for every real Hilbert space $H$, every $f \in \mathcal{F}_{\mu, L}(H)$, and every FSLFOM trajectory $(x_0, \dots, x_N)$ with reference point $x_\star$ ($g_\star = 0$) and basis $P = [x_0 - x_\star, g_0, \dots, g_N]$, the exact algebraic identity

$$
\tau \mathcal{I}(G, F) - \mathcal{P}(G, F) = \sum_{i \neq j} \lambda_{ij} \bigl(-\operatorname{tr}(A_{ij} G) - a_{ij}^\top F\bigr) + \sum_{r=1}^{k} \|P v_r\|_H^2
$$

holds identically. Because each interpolation residual $Q_{ij} := -\operatorname{tr}(A_{ij} G) - a_{ij}^\top F \ge 0$, every $\lambda_{ij} \ge 0$, and every squared Hilbert norm $\|P v_r\|_H^2 \ge 0$, it follows immediately that $\mathcal{P}(G, F) \le \tau \mathcal{I}(G, F) \le \tau D$.

Proof: using $\operatorname{tr}(S G) = \operatorname{tr}\!\bigl((\sum_{r=1}^k v_r v_r^\top) P^\top P\bigr) = \sum_{r=1}^k \|P v_r\|_H^2$ together with the definition of $S(\lambda, \tau)$ and the function-value balance $\tau b - c + \sum_{i \neq j} \lambda_{ij} a_{ij} = 0$ verifies the identity term by term. Notably, verifying a dual PEP certificate requires only elementary algebra and positive semidefiniteness of $S(\lambda, \tau)$, never invoking SDP duality.

## Depends on

- [Dual Performance Estimation semidefinite program](dual-pep-semidefinite-program.md)
- [Factored certificate gives a lower bound for the semidefinite program](../../../convex-programs-and-certificates/factored-semidefinite-programming-lower-bound/factored-certificate-mem-lower-bounds.md)
- [The trace of a product of positive semidefinite matrices has nonnegative real part](../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/trace-of-a-product-of-psd-matrices/trace-mul-nonneg-re.md)

## Proof depends on

- [Dual Performance Estimation semidefinite program](dual-pep-semidefinite-program.md)
- [Factored certificate gives a lower bound for the semidefinite program](../../../convex-programs-and-certificates/factored-semidefinite-programming-lower-bound/factored-certificate-mem-lower-bounds.md)
- [The trace of a product of positive semidefinite matrices has nonnegative real part](../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/trace-of-a-product-of-psd-matrices/trace-mul-nonneg-re.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3.3, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 3.1, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
