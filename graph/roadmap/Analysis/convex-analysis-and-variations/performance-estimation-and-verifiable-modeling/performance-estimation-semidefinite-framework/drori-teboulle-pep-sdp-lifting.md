# Drori–Teboulle semidefinite lifting of PEP

Lifting the finite-dimensional interpolation PEP for an $N$-step FSLFOM over $\mathcal{F}_{\mu, L}(\mathbb{R}^d)$ into the Gram matrix $G = P^\top P \in \mathbb{S}^{N+2}_+$ and function-value vector $F \in \mathbb{R}^{N+1}$ yields a convex semidefinite program whose optimal value upper-bounds the exact worst-case performance in every dimension $d \ge 1$.

Let $0 \le \mu < L < \infty$, let $N \ge 1$, let $\mathcal{M}$ be an $N$-step FSLFOM, and suppose the performance criterion $\mathcal{P}(G, F) = \operatorname{tr}(C G) + c^\top F$ and initial condition $\mathcal{I}(G, F) = \operatorname{tr}(B G) + b^\top F \le D$ ($D > 0$) are linear in $(G, F) \in \mathbb{S}^{N+2} \times \mathbb{R}^{N+1}$. Each pairwise $\mathcal{F}_{\mu, L}$ interpolation condition for $(i, j) \in I \times I$ ($I = \{0, \dots, N, \star\}$, $i \neq j$) takes the linear form

$$
\operatorname{tr}(A_{ij} G) + a_{ij}^\top F \le 0
$$

for explicit symmetric matrices $A_{ij} \in \mathbb{S}^{N+2}$ and vectors $a_{ij} \in \mathbb{R}^{N+1}$ determined solely by $\mu$, $L$, and the step array $\mathbf{h}$. Dropping the rank constraint $\operatorname{rank}(G) \le d$ produces the **primal PEP semidefinite program**:

$$
\text{(P-PEP)} \qquad \sup_{G \in \mathbb{S}^{N+2},\, F \in \mathbb{R}^{N+1}} \bigl\{\, \operatorname{tr}(C G) + c^\top F : \operatorname{tr}(A_{ij} G) + a_{ij}^\top F \le 0\;\; \forall i \neq j,\;\; \operatorname{tr}(B G) + b^\top F \le D,\;\; G \succeq 0 \,\bigr\}.
$$

For every $d \ge 1$, the optimal value of (P-PEP) satisfies $w(\mathcal{M}, \mathcal{F}_{\mu, L}, N, D, d) \le \operatorname{val}(\text{P-PEP})$, because every $d$-dimensional feasible iterate-gradient configuration $P \in \mathbb{R}^{d \times (N+2)}$ yields a feasible matrix $G = P^\top P \succeq 0$ with the same objective value.

## Depends on

- [Finite-dimensional interpolation reduction of PEP](finite-dimensional-interpolation-reduction-of-pep.md)
- [Gram-matrix representation of first-order iterates](gram-matrix-representation-of-iterates.md)
- [Rank-constrained Gram-matrix realization](rank-constrained-gram-matrix-realization.md)

## Proof depends on

- [Finite-dimensional interpolation reduction of PEP](finite-dimensional-interpolation-reduction-of-pep.md)
- [Gram-matrix representation of first-order iterates](gram-matrix-representation-of-iterates.md)
- [Rank-constrained Gram-matrix realization](rank-constrained-gram-matrix-realization.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 3, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Theorem 5, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
