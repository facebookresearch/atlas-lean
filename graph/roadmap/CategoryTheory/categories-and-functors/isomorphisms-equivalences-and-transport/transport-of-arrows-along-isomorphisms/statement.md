# Transport of arrows along isomorphisms: definition

In a category $C$, let $a:X\cong X'$ and $b:Y\cong Y'$ be isomorphisms, where the primed letters denote the new endpoints. Transport sends each $f:X\to Y$ to $b\circ f\circ a^{-1}:X'\to Y'$. This is a bijection; it sends an arrow back by composing with $a$ at the source and $b^{-1}$ at the target.

Source: Mathlib, [`CategoryTheory.Iso.homCongr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/HomCongr.lean#L42 "CategoryTheory.Iso.homCongr").
