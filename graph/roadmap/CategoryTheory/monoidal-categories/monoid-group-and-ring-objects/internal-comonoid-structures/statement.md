# Internal comonoid structures

In a monoidal category with tensor unit $I$, a comonoid structure on an object $X$ consists of a counit $X\to I$ and comultiplication $X\to X\otimes X$. Applying the counit to either output recovers the identity up to the unitor; splitting twice on either side gives the same triple output up to the associator.

Source: Mathlib, [`CategoryTheory.ComonObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Comon_.lean#L41 "CategoryTheory.ComonObj").
