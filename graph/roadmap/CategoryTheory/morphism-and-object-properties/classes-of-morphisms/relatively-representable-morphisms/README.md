# Relatively representable morphisms

Given a functor $F:C\to D$, an arrow $f:X\to Y$ of $D$ is relatively representable if for every $a$ in $C$ and $g:F(a)\to Y$ there are $b$ in $C$, $s:b\to a$, and $t:F(b)\to X$ such that $F(b)$, with projections $t$ and $F(s)$, is a pullback of $f$ and $g$.

## Idea

The requirement is on one projection as well as on the pullback object: the projection to $F(a)$ must be the image of an arrow into $a$.

## Statements

- [Representing base changes along a functor](definition.md) (`CategoryTheory.Functor.relativelyRepresentable`)
