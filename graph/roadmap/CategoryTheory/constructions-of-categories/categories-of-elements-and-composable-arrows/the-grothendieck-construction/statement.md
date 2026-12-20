# The Grothendieck construction: definition

For a functor $F:C\to\mathrm{Cat}$, the total category has objects $(c,x)$ with $x$ in $F(c)$. An arrow to $(d,y)$ is a pair $(u:c\to d,v:F(u)(x)\to y)$. The identity uses the two identities. To compose with $(w,t)$, compose the base arrows and then use $t\circ F(w)(v)$ in the target fibre, identifying the images by functoriality.

Source: Mathlib, [`CategoryTheory.Grothendieck`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Grothendieck.lean#L72 "CategoryTheory.Grothendieck").
