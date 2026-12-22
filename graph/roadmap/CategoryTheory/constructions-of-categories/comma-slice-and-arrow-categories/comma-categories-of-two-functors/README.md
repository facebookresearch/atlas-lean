# Comma categories of two functors

For functors $L:A\to T$ and $R:B\to T$, a comma object consists of $a$ in $A$, $b$ in $B$, and an arrow $h:L(a)\to R(b)$. A morphism to $(a',b',h')$ is a pair $(u:a\to a',v:b\to b')$ satisfying $R(v)\circ h=h'\circ L(u)$. Identities and composition act in the two coordinates.

## Idea

The endpoints may vary in different categories. The functors bring them into a common category so that they can be joined by an arrow.

## Statements

- [Comma categories of two functors: definition](statement.md) (`CategoryTheory.Comma`)

## In Mathlib

- [If both source categories are locally small in the same universe, so is the comma category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/LocallySmall.lean#L28 "CategoryTheory.Comma.locallySmall")
