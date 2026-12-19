# Yan-Helmke-Moore global convergence of Oja's subspace flow

Oja's subspace flow on matrices preserves orthonormality, exists for all time, and drives the column space of every generic initial matrix to the dominant invariant subspace of the input covariance, exponentially fast.

Let $C \in \mathbb{R}^{n \times n}$ be symmetric positive definite with eigenvalues $\lambda_1 \ge \dots \ge \lambda_p > \lambda_{p+1} \ge \dots \ge \lambda_n > 0$, let $V_p$ be the span of the top $p$ eigenvectors, and consider $\dot W = C W - W W^\top C W$ for $W(t) \in \mathbb{R}^{n \times p}$, $1 \le p < n$, with $W(0) = W_0$ of full rank $p$ and column space not containing a nonzero vector orthogonal to $V_p$.

**Theorem (Yan, Helmke and Moore, 1994).** Under the hypotheses above, the solution exists for all $t \ge 0$, the Stiefel manifold $\{W^\top W = I_p\}$ is invariant and attracting, and the column space of $W(t)$ converges to $V_p$ exponentially:

$$
\operatorname{dist}\big(\operatorname{col} W(t),\, V_p\big) \le K e^{-(\lambda_p - \lambda_{p+1}) t} \qquad (t \ge 0) ,
$$

for a constant $K$ depending on $W_0$; the flow is solved explicitly through a matrix Riccati equation.

## Depends on

None.

## Proof depends on

- [Convergence of the averaged Oja rule](../../convergence-of-oja-s-principal-component-rule/tendsto-oja.md)
- [Courant–Fischer min–max, extremal subspace form](../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-tail-submodule.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Invariance and attraction of the Stiefel manifold under the flow.
2. Explicit solution of the flow via a matrix Riccati equation.
3. Global convergence of the column space to the principal subspace with exponential rate.

## Sources

- [W.-Y. Yan, U. Helmke and J. B. Moore, *Global analysis of Oja's flow for neural networks*, IEEE Trans. Neural Netw. 5 (1994), 674-683](https://doi.org/10.1109/72.317720)
