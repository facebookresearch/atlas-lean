# Normal monomorphisms: definition

Let $f:X\to Y$ be an arrow of a category with zero morphisms. A normal monomorphism structure on $f$ specifies an object $Z$ and an arrow $g:Y\to Z$ with $g\circ f=0$. It also exhibits $f$ as a kernel of $g$: for every $h:T\to Y$ with $g\circ h=0$, there is exactly one $u:T\to X$ with $f\circ u=h$.

Source: Mathlib, [`CategoryTheory.NormalMono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/NormalMono/Basic.lean#L45 "CategoryTheory.NormalMono").
