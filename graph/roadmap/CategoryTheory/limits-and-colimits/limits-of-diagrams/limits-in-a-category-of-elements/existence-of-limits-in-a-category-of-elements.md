# Existence of limits in a category of elements

Let $A:C\to\mathrm{Type}_w$ be a functor to types in universe $w$, and let $I$ be a category whose type of objects is equivalent to a type in $w$. The category of elements of $A$ has pairs $(c,x)$ with $x\in A(c)$ as objects; an arrow to $(d,y)$ is a map $u:c\to d$ with $A(u)(x)=y$. If $C$ has limits of shape $I$ and $A$ preserves them, the category of elements of $A$ has limits of shape $I$.

Source: Mathlib, [`CategoryTheory.Functor.Elements.instHasLimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Elements.lean#L108 "CategoryTheory.Functor.Elements.instHasLimitsOfShape").
