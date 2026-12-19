# The hom bifunctor: definition

For a category $C$ the hom bifunctor from $C^{\mathrm{op}}\times C$ to sets in the hom-universe of $C$ sends $(X,Y)$ to the arrows $X\to Y$. Given $a:X'\to X$ and $b:Y\to Y'$, the induced function sends $h$ to $b\circ h\circ a$.

Source: Mathlib, [`CategoryTheory.Functor.hom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Hom.lean#L35 "CategoryTheory.Functor.hom").
