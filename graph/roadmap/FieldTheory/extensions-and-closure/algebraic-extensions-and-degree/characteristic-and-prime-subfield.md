# Characteristic of a field

Let $F$ be a field and, for a natural number $n$, write $n \cdot 1_F = 1_F + \dots + 1_F$ ($n$ terms). The *characteristic* of $F$ is the unique natural number $p$ such that, for every natural number $n$, $n \cdot 1_F = 0$ if and only if $p$ divides $n$.

## Remarks

The credited Mathlib declaration is this natural number, defined in the same way for every semiring. The smallest subfield is the subject of [Every field has a smallest subfield, a copy of the rationals or of a prime field](smallest-subfield-of-a-field.md).

## Sources

- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (compiled 14 July 2026), Chapter 9 (Fields), Definition 9.5.1, Tag 09FR, <https://stacks.math.columbia.edu/tag/09FR>.
- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 1, section "The characteristic of a field", pp. 8–9, for the terms characteristic zero and characteristic $p$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`ringChar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Defs.lean#L154 "ringChar").
