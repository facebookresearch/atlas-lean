# Convergence of the ordered rank-one expansion

Let $E\ne0$ be a separable real or complex Banach space with $\lambda$-BAP, $\lambda\ge1$. Let $(U_n)$ be the approximants converging to identity and take the block list $(A_j)$ and tolerances from the prefix construction. Then $\sum_{j=1}^kA_jx\to x$ for every $x\in E$ in the natural-number order.

## Proof sketch

At block position $(n,s)$, the error is bounded by $\|U_{n-1}x-x\|+(1+\epsilon_n)\|(U_n-U_{n-1})x\|$. It tends to zero. The uniform prefix bound and the compact finite-net theorem give compact uniformity.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [A bounded approximating sequence from separable BAP](separable-lambda-bap-approximating-sequence.md)
- [Indexing positive finite blocks](positive-block-indexing.md)
- [Uniform norm bounds for global prefixes](global-prefix-operator-bound.md)

## Proof depends on

- [A bounded approximating sequence from separable BAP](separable-lambda-bap-approximating-sequence.md)
- [Bounded pointwise convergence is uniform on compact sets](../../bounded-pointwise-compact-uniform-convergence.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Theorem 1.2 first estimate, printed p. 5.
