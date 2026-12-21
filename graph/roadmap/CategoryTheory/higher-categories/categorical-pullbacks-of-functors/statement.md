# Categorical pullbacks of functors: definition

For functors $F:A\to B$ and $G:C\to B$, the categorical pullback has objects $(a,c,e)$ with $e:F(a)\cong G(c)$. An arrow to $(a',c',e')$ is a pair $u:a\to a'$, $v:c\to c'$ satisfying $G(v)\circ e=e'\circ F(u)$ on the forward maps. Identities and composition are taken in $A$ and $C$.

Source: Mathlib, [`CategoryTheory.Limits.CategoricalPullback`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Categorical/Basic.lean#L81 "CategoryTheory.Limits.CategoricalPullback").
