# The category of elements: definition

Given a set-valued functor $F:C\to\mathrm{Set}$, its category of elements has objects $(c,x)$ for $x\in F(c)$. An arrow to $(d,y)$ is an arrow $u:c\to d$ satisfying $F(u)(x)=y$. The identity and composite use the corresponding arrows of $C$.

Source: Mathlib, [`CategoryTheory.Functor.Elements`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Elements.lean#L48 "CategoryTheory.Functor.Elements").

[Structure and operations at the same Mathlib pin](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Elements.lean#L85).
