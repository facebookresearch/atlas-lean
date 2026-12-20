# The initial functor condition

A functor $F:C\to D$ is initial if for each object $d$ of $D$ the category of arrows $F(c)\to d$ is nonempty and connected by zigzags. A morphism from $u:F(c)\to d$ to $v:F(c')\to d$ is an arrow $a:c\to c'$ with $v\circ F(a)=u$.

Source: Mathlib, [`CategoryTheory.Functor.Initial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Final.lean#L99 "CategoryTheory.Functor.Initial").
