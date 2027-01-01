# End of an enriched functor into the base

Let $V$ be symmetric monoidal closed. Assume its underlying category $V_0$ is
locally small and has all small limits. Let $A$ be a $V$-category and let
$T:A^{\mathrm{op}}\otimes A\to V$ be a $V$-functor.
Here $A^{\mathrm{op}}$ reverses the hom-objects using the symmetry for composition,
and $V$ has its internal hom $[U,W]$ as hom-object from $U$ to $W$.

For objects $x,y$ of $A$ put $H=A(x,y)$. The hom-object maps of the two partial
functors are

$$
\begin{aligned}
T(x,-)_{xy}&:H\to [T(x,x),T(x,y)],\\
T(-,y)_{yx}&:H\to [T(y,y),T(x,y)].
\end{aligned}
$$

Under the natural bijection $V_0(H,[U,W])\cong V_0(U,[H,W])$ write their transposes as

$$
\begin{aligned}
\rho_{xy}&:T(x,x)\to[H,T(x,y)],\\
\sigma_{xy}&:T(y,y)\to[H,T(x,y)].
\end{aligned}
$$

An **end** consists of an object $K$ of $V$ and a family of maps $\lambda_x:K\to T(x,x)$
which is extraordinarily $V$-natural, meaning that
$\rho_{xy}\circ\lambda_x=\sigma_{xy}\circ\lambda_y$ for every $x,y$, and universal
in the following sense. For any object $X$ of $V$ and any family
$u_x:X\to T(x,x)$ satisfying the same equations, there is exactly one $f:X\to K$
with $\lambda_x\circ f=u_x$ for all $x$. Write $K=\int_{x\in A} T(x,x)$.
The quantification over families includes the empty family when $A$ has no objects.

## Depends on

- [Enriched category](../categories-enriched-in-a-monoidal-category/statement.md)
- [Enriched functor](enriched-functor.md)
- [Tensor product hom-objects](../enriched-tensor-product/e-hom-tensor-eq.md)
- [Monoidal closed category](../../monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)
- [Limit of a diagram](../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)
- [Product relation families](../../limits-and-colimits/shapes-of-limits/products-coproducts-and-cofans/product-relation-mapping/family.md)

## Proof depends on

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.4, (1.19)–(1.20);
  §1.6, (1.28); §1.7, (1.40); §2.1, p. 27, definition of the end and (2.1).
