# Limits in a category of elements

Let $A:C\to\mathrm{Type}_w$ be a functor to types in universe $w$, and let $I$ be a category whose type of objects is equivalent to a type in $w$. The category of elements of $A$ has pairs $(c,x)$ with $x\in A(c)$ as objects; an arrow to $(d,y)$ is a map $u:c\to d$ with $A(u)(x)=y$. If $C$ has limits of shape $I$ and $A$ preserves them, the category of elements of $A$ has limits of shape $I$.

## Idea

A cone of elements is an underlying cone together with compatible elements. Preservation of the limit provides an element above its vertex corresponding to that compatible family.

## Statements

- [Existence of limits in a category of elements](existence-of-limits-in-a-category-of-elements.md) — `CategoryTheory.Functor.Elements.instHasLimitsOfShape`.
