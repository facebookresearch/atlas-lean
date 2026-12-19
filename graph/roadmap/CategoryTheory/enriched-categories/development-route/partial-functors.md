# When two families of partial enriched functors fit together

Let $V$ be symmetric monoidal with locally small underlying category $V_0$ and symmetry
$c$. Let $A,B,C$ be $V$-categories. Suppose we have $V$-functors $P_x:B\to C$ for
$x$ in $A$ and $Q_y:A\to C$ for $y$ in $B$, with $P_x y=Q_y x=T(x,y)$ on objects.

A partial functor fixes one variable by inserting its object as a functor from the
unit $V$-category (one object with hom-object the tensor unit). For example,
$T(x,-)$ is the restriction along $B\cong\mathcal I\otimes B\to A\otimes B$, where
$\mathcal I$ denotes that unit category and the last functor is $x\otimes 1_B$.

There is a $V$-functor $T:A\otimes B\to C$ with partial functors $T(x,-)=P_x$ and
$T(-,y)=Q_y$ if and only if the following holds for every $x,x'$ in $A$ and $y,y'$
in $B$. Put $H=A(x,x')$ and $K=B(y,y')$. As maps from $H\otimes K$ to
$C(T(x,y),T(x',y'))$ we require

$$
m\circ\big((Q_y)_{xx'}\otimes(P_{x'})_{yy'}\big)
=
m\circ\big((P_x)_{yy'}\otimes(Q_{y'})_{xx'}\big)\circ c_{H,K}.
$$

Here subscripts on the functors denote their hom-object maps, and $m$ composes in $C$
in order of application. The two routes go through $T(x',y)$ and $T(x,y')$,
respectively. When the condition holds, $T$ is unique and its hom-object map is
this common composite.

## Depends on

- [Enriched category](../categories-enriched-in-a-monoidal-category/statement.md)
- [Enriched functor](enriched-functor.md)
- [Hom-objects in a tensor product of enriched categories](../enriched-tensor-product/e-hom-tensor-eq.md)
- [Identities in the tensor product](../enriched-tensor-product/e-id-tensor-eq.md)
- [Composition in the tensor product](../enriched-tensor-product/e-comp-tensor-eq.md)

## Proof depends on

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.3, p. 10, for the unit
  category and objects as functors; §1.4, pp. 12–13, (1.17)–(1.18) and (1.20)–(1.21),
  with composites written first arrow first here.
