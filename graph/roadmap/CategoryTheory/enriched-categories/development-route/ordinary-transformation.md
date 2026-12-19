# Ordinary transformation between underlying functors

Let $V$ be monoidal with locally small underlying category $V_0$ and unit $I$.
Let $A,B$ be $V$-categories and $F,G:A\to B$ be [$V$-functors](enriched-functor.md).
An **ordinary transformation** here is a [natural transformation](../../categories-and-functors/natural-transformation.md)
between the [underlying functors](underlying-functor.md) $F_0,G_0:A_0\to B_0$.

Thus a component at $x$ is an arrow $\alpha_x:I\to B(Fx,Gx)$ of $V_0$. For every
pair $x,y$ and every $f:I\to A(x,y)$ the equation in $B_0$ is

$$
\alpha_y\circ F_0(f)=G_0(f)\circ\alpha_x.
$$

This is a condition on individual arrows of $A_0$, not a requirement to give an
equality of maps out of the hom-object $A(x,y)$.

## Sources

- Mathlib, [`CategoryTheory.EnrichedNatTrans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L447-L449 "CategoryTheory.EnrichedNatTrans"),
  the field `out`.
- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.3, pp. 10–11,
  the ordinary naturality condition discussed after (1.13).
