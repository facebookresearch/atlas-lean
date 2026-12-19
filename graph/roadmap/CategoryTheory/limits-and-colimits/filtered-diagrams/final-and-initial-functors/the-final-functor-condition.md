# The final functor condition

A functor $F:C\to D$ is final if for each object $d$ of $D$ the category of arrows $d\to F(c)$ is connected: it is nonempty and any two objects are joined by a zigzag. A morphism from $u:d\to F(c)$ to $v:d\to F(c')$ is an arrow $a:c\to c'$ with $F(a)\circ u=v$.

Source: Mathlib, [`CategoryTheory.Functor.Final`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Final.lean#L91 "CategoryTheory.Functor.Final").
