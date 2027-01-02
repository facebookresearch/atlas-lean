# Underlying ordinary functor of an enriched functor

Let $V$ be monoidal with locally small underlying category $V_0$ and unit $I$. Let
$F:A\to B$ be a [$V$-functor](enriched-functor.md) between $V$-categories, with
hom-object maps $F_{xy}$. Its underlying [functor](../../categories-and-functors/functor.md)
$F_0:A_0\to B_0$ between the [underlying categories](underlying-category.md) sends
$x$ to $Fx$. For any objects $x,y$ it acts on arrows by

$$
\begin{aligned}
V_0(I,A(x,y))&\longrightarrow V_0(I,B(Fx,Fy)),\\
f&\longmapsto F_{xy}\circ f.
\end{aligned}
$$

## Sources

- Mathlib, [`CategoryTheory.EnrichedFunctor.forget`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L349-L360 "CategoryTheory.EnrichedFunctor.forget").
- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.3, p. 10, (1.11)–(1.13).
