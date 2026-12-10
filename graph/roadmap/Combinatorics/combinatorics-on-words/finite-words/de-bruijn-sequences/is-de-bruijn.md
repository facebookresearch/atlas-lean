# De Bruijn sequence of order `n`

A list `w` over a finite alphabet `α` with
`k = Fintype.card α` symbols, read as a circular word, is a de Bruijn sequence of order `n` when
its length is `k ^ n` and every word `u` of length `n` occurs exactly once as a cyclic window:
there is exactly one position `i < w.length` with `cyclicWindow w i n = u`.

## Sources

- V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets", *Information Processing Letters* 168 (2021), 106085, Section 1; arXiv:1907.00056.
