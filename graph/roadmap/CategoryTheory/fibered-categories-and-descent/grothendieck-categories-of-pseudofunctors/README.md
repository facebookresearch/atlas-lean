# Grothendieck categories of pseudofunctors

Let $F$ be a covariant pseudofunctor from a category $S$ (with only identity 2-morphisms) to categories. The total category has objects $(s,x)$ with $x$ in $F(s)$. Its arrows from $(s,x)$ to $(t,y)$ are pairs $(u:s\to t,v:F(u)(x)\to y)$. Identities use the identity comparison of $F$; composition uses its composite comparison to identify transport along two successive base arrows with transport along their composite, then composes the transported fibre arrows.

## Idea

Imagine a diagram of categories in which travelling from s to t to u and travelling directly from s to u return isomorphic, not equal, objects. The composition comparison lets the second fibre arrow start at the right object.

## Statements

- [Grothendieck categories of pseudofunctors: definition](statement.md) (`CategoryTheory.Pseudofunctor.Grothendieck.category`)
