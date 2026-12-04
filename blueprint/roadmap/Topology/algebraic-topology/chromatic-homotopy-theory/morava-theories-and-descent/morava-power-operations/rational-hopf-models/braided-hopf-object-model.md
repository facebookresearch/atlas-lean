# The fixed braided Hopf-object model

Let C be any category with a monoidal and braided structure, and X an object. CategoryTheory.HopfObj X is the data of a monoid and comonoid structure on X, with the four BimonObj compatibilities: Delta preserves multiplication using the middle braiding, Delta preserves the unit, the counit preserves multiplication, and counit after unit is the identity of the tensor unit. It additionally specifies S:X→X and both antipode equations

$$
\mu(S\otimes1)\Delta=\eta\epsilon,\qquad\mu(1\otimes S)\Delta=\eta\epsilon.
$$

All monoid associativity/unit and comonoid coassociativity/counit laws are inherited. No commutativity or cocommutativity assumption belongs to this generic class.

## Sources

- The mathlib Community, mathlib4 atfc4f59e577feb1a4956671bc04ac18aaaf8cd842. — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Bimon_.lean), BimonObj,lines44–56,allfour compatibilityfields; generic braided C.
- The mathlib Community, mathlib4 atfc4f59e577feb1a4956671bc04ac18aaaf8cd842. — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Hopf_.lean), HopfObj,lines36–43; Hopf,lines58–65; morphism conventionlines76–82. Fixed general model,not ordinary ungraded field HopfAlgebra.
