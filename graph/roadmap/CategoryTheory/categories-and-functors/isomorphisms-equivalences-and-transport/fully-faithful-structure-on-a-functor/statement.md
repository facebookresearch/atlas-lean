# Fully faithful structure on a functor: definition

For a functor $F:C\to D$, a fully faithful structure chooses for each arrow $h:F(X)\to F(Y)$ a preimage in $C(X,Y)$. The image of this preimage must equal $h$, and the preimage of $F(f)$ must equal $f$ for every arrow $f:X\to Y$.

Source: Mathlib, [`CategoryTheory.Functor.FullyFaithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L128 "CategoryTheory.Functor.FullyFaithful").
