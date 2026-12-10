# Degree of a field extension

Let $F$ be a field. An *extension* of $F$ is a field $E$ that contains $F$ as a subfield; equivalently, it is an
$F$-algebra whose underlying ring is a field. Multiplication in $E$ makes $E$ a vector space over $F$. The *degree* of
the extension, written $[E : F]$, is the dimension of $E$ as an $F$-vector space. The extension is *finite* if
$[E : F]$ is finite, and *quadratic* or *cubic* if $[E : F]$ is $2$ or $3$.

## Remarks

The credited Mathlib declaration is the dimension of a module over a ring as a cardinal number; for $E$ over $F$ it is $[E : F]$. Its natural-number version `Module.finrank` is $0$ when the dimension is infinite.

## Sources

- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 1, section "Extensions", p. 14.
- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (compiled 14 July 2026), Chapter 9 (Fields), Definition 9.6.2 (field extension), Tag 09FV, <https://stacks.math.columbia.edu/tag/09FV>, and Definition 9.7.1 (degree, finite extension), Tag 09G3, <https://stacks.math.columbia.edu/tag/09G3>.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Module.rank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Basic.lean#L68 "Module.rank").
