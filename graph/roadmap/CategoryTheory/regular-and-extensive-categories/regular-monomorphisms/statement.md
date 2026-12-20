# Regular monomorphisms: definition

Regular monomorphism data for an arrow $f:X\to Y$ consist of an object $Z$ and two arrows $a,b:Y\to Z$ equalised by $f$, together with the equalizer universal property: for every $u:T\to Y$ with $au=bu$ there is a unique $v:T\to X$ with $fv=u$.

Source: Mathlib, [`CategoryTheory.RegularMono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/RegularMono.lean#L56 "CategoryTheory.RegularMono").
