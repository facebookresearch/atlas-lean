# Comma categories of two functors: definition

For functors $L:A\to T$ and $R:B\to T$, a comma object consists of $a$ in $A$, $b$ in $B$, and an arrow $h:L(a)\to R(b)$. A morphism to $(a',b',h')$ is a pair $(u:a\to a',v:b\to b')$ satisfying $R(v)\circ h=h'\circ L(u)$. Identities and composition act in the two coordinates.

Source: Mathlib, [`CategoryTheory.Comma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Basic.lean#L67 "CategoryTheory.Comma").
