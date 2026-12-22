# The arrow category: definition

The arrow category of $C$ has the morphisms of $C$ as its objects. An arrow from $f:X\to Y$ to $g:X'\to Y'$ is a pair $(a:X\to X',b:Y\to Y')$ with $b\circ f=g\circ a$. Identities are pairs of identities, and composition composes the respective sides of the squares.

Source: Mathlib, [`CategoryTheory.Arrow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Arrow.lean#L34 "CategoryTheory.Arrow").
