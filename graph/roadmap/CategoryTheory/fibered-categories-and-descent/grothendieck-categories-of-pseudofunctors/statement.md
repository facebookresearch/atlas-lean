# Grothendieck categories of pseudofunctors: definition

Let $F$ be a covariant pseudofunctor from a category $S$ (with only identity 2-morphisms) to categories. The total category has objects $(s,x)$ with $x$ in $F(s)$. Its arrows from $(s,x)$ to $(t,y)$ are pairs $(u:s\to t,v:F(u)(x)\to y)$. Identities use the identity comparison of $F$; composition uses its composite comparison to identify transport along two successive base arrows with transport along their composite, then composes the transported fibre arrows.

Source: Mathlib, [`CategoryTheory.Pseudofunctor.Grothendieck.category`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Grothendieck.lean#L136 "CategoryTheory.Pseudofunctor.Grothendieck.category").
