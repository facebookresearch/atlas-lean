# The category of elements

Given a set-valued functor $F:C\to\mathrm{Set}$, its category of elements has objects $(c,x)$ for $x\in F(c)$. An arrow to $(d,y)$ is an arrow $u:c\to d$ satisfying $F(u)(x)=y$. The identity and composite use the corresponding arrows of $C$.

## Idea

For a constant functor on a set, each element labels a separate copy of the base category: a morphism cannot switch labels.

## Statements

- [The category of elements: definition](statement.md) (`CategoryTheory.Functor.Elements`)
