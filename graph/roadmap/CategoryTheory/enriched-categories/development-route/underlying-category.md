# Underlying ordinary category of an enriched category

Let $V$ be monoidal with locally small underlying category $V_0$, tensor unit $I$ and
left unitor $l$. For a [$V$-category](../categories-enriched-in-a-monoidal-category/statement.md) $A$ with identity maps $j$
and composition maps $m$, the underlying [category](../../categories-and-functors/category.md)
$A_0$ has the objects of $A$ and hom-sets

$$
A_0(x,y)=V_0(I,A(x,y)).
$$

The identity at $x$ is $j_x$. For $f:I\to A(x,y)$ and $g:I\to A(y,z)$ the composite
$g\circ f$ in $A_0$ is the following arrow of $V_0$, with tensor factors in order of
application:

$$
I\xrightarrow{l_I^{-1}} I\otimes I
\xrightarrow{f\otimes g} A(x,y)\otimes A(y,z)
\xrightarrow{m_{xyz}} A(x,z).
$$

## Sources

- Mathlib, [`CategoryTheory.categoryForgetEnrichment`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L234-L242 "CategoryTheory.categoryForgetEnrichment");
  see also the [identity and composition formulas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L264-L279).
- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.3, p. 10, (1.10),
  with the tensor arguments written in reverse order here.
