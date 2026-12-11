# Gâteaux derivative on an open subset of a Banach space

Let $U$ be open in a real Banach space $X$, let $Y$ be a real Banach space, and take $f:U\to Y$ and $x\in U$. For $h\in X$ its directional derivative at $x$ along $h$ is the norm limit

$$\delta f(x;h)=\lim_{t\to0}\frac{f(x+th)-f(x)}t$$

when this two-sided limit exists. In this convention $f$ is Gâteaux differentiable at $x$ if all these limits exist and $h\mapsto\delta f(x;h)$ is linear. This linear map is the Gâteaux derivative $D_G f(x)$.

## Depends on

- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=12), §13.3, Definition 13.9, (13.15), printed p. 389.
- [Pinned Mathlib line derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LineDeriv/Basic.lean#L81): the predicate for one direction asks for the derivative of the scalar-parameter restriction. The totalized line derivative is zero when the derivative does not exist; neither definition alone imposes linearity across directions.
