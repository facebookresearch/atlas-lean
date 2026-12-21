# Degree of a field extension

Let $F$ be a field and $E$ a field containing $F$ as a subfield, an *extension* of $F$. Multiplication in $E$ makes $E$ a vector space over $F$, and the *degree* $[E : F]$ of the extension is the dimension of this vector space.

## Remarks

The credited Mathlib declaration is the dimension of a module over a ring as a cardinal number; for $E$ over $F$ it is $[E : F]$. For the natural-number convention in infinite dimension, see [Module.finrank_of_infinite_dimensional](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean#L173 "Module.finrank_of_infinite_dimensional").

## Sources

- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 1, section "Extensions", p. 14.
- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (compiled 14 July 2026), Chapter 9 (Fields), Definition 9.6.2 (field extension), Tag 09FV, <https://stacks.math.columbia.edu/tag/09FV>, and Definition 9.7.1 (degree, finite extension), Tag 09G3, <https://stacks.math.columbia.edu/tag/09G3>.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Module.rank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Basic.lean#L68 "Module.rank").
