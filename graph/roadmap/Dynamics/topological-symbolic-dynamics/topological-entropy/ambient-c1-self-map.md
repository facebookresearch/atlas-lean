# C¹ self-maps of the sphere product by local extension

Let $q$ be a positive integer. Regard the [sphere product](sphere-product-for-the-entropy-example.md)
$X_q=S^1\times(S^2)^{q+1}$ as a subset of $E_q=\mathbb R^2\times(\mathbb R^3)^{q+1}$.
A continuous map $f:X_q\to X_q$ is **of class $C^1$** if for every $x\in X_q$
there are an open set $U\subseteq E_q$ containing $x$ and a continuously
differentiable map $F:U\to E_q$ such that

$$
F(y)=f(y)\qquad\text{for all }y\in U\cap X_q.
$$

Both $U$ and $F$ may depend on $x$. The extension need not take values in
$X_q$ outside the intersection.

## Depends on

- [The sphere product for the entropy example](sphere-product-for-the-entropy-example.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

None.

## Sources

- ATLAS, [*A noninvertible C¹ map with zero entropy and homological growth, as a statement*](https://github.com/facebookresearch/atlas-lean/commit/8921593030753227e20a368fc267728b461bc88c) (9 December 2026, line 3, local extension condition).
