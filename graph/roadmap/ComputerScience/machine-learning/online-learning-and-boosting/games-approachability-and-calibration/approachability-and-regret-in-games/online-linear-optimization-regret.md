# Regret for online linear optimization on a compact convex set

Let $K\subseteq\mathbb R^d$ be nonempty, compact and convex. An online linear
optimization algorithm $L$ chooses $x_t=L(f_1,\ldots,f_{t-1})\in K$. It then
observes $f_t\in\mathbb R^d$ and incurs the loss $\langle f_t,x_t\rangle$.
For $T\ge 1$ its regret on $f_{1:T}=(f_1,\ldots,f_T)$ compares the total loss
with the least total loss of a single decision used in every round:

$$
R_T(L;f_{1:T})=
\sum_{t=1}^T\langle f_t,x_t\rangle
-\min_{x\in K}\sum_{t=1}^T\langle f_t,x\rangle.
$$

The no-regret criterion is $R_T(L;f_{1:T})=o(T)$ along every sequence of
loss vectors with bounded norms.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Online convex optimization protocol and projected online gradient descent](../../online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md)
- [Regret against a fixed strategy](../../../../../GameTheory/noncooperative-games/no-regret-dynamics/regret.md)

## Proof depends on

None.

## Sources

- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and No-Regret Learning are Equivalent*](https://proceedings.mlr.press/v19/abernethy11b/abernethy11b.pdf), COLT 2011, PMLR 19, §3, Definition 9 and the no-regret criterion before Theorem 10, p. 33, and §4.2, Figure 2, p. 36, for the compact convex decision set.
