# Categorical pullbacks of functors

For functors $F:A\to B$ and $G:C\to B$, the categorical pullback has objects $(a,c,e)$ with $e:F(a)\cong G(c)$. An arrow to $(a',c',e')$ is a pair $u:a\to a'$, $v:c\to c'$ satisfying $G(v)\circ e=e'\circ F(u)$ on the forward maps. Identities and composition are taken in $A$ and $C$.

## Idea

The image objects need not be equal. The comparison isomorphism is part of each object and must be respected by maps.

## Statements

- [Categorical pullbacks of functors: definition](statement.md) (`CategoryTheory.Limits.CategoricalPullback`)
