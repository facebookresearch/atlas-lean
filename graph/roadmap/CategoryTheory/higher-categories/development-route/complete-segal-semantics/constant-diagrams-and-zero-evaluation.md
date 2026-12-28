# Constant diagrams are left adjoint to evaluation at a terminal object

Let $D$ be a small category with a terminal object $0$; the case needed for $n$-fold Segal spaces is $D=\Delta^n$, the $n$-fold product of the simplex category, with terminal object $([0],\dots,[0])$. The category of functors $X:D^{\mathrm{op}}\to\mathbf{SSet}$ is simplicially enriched: $\operatorname{Map}(X,Y)$ is the simplicial set whose $m$-simplices are the natural transformations $X\times\Delta[m]\to Y$, where $\Delta[m]$ is regarded as a constant functor.

For a simplicial set $K$ let $cK$ be the constant functor with value $K$. For every $K$ and every $X$, evaluation at $0$ is an isomorphism of simplicial sets

$$
\operatorname{Map}(cK,X)\;\xrightarrow{\ \cong\ }\;\operatorname{Map}(K,X(0)),
$$

natural in $K$ and in $X$. So $c$ is left adjoint to evaluation at $0$ as a simplicially enriched functor. The unit $K\to(cK)(0)$ is the identity, and the counit $c(X(0))\to X$ is at $d\in D$ the map $X(0)\to X(d)$ induced by the unique morphism $d\to0$.

## Depends on

- [Simplicial set](../../../../Topology/simplicial-homotopy-theory/simplicial-set.md)

## Expansion

A good expansion writes the inverse isomorphism through the counit and also records that $cK$ is the product of $K$ with the presheaf represented by $0$.

## Sources

- ATLAS, [Simplicial set](../../../../Topology/simplicial-homotopy-theory/simplicial-set.md), for the definition only. The adjunction is derived here.
