# Cyclic window of a circular word

For a list `w`, read as a circular word, a position `i`
and a length `m`, `cyclicWindow w i m` is the list of the `m` symbols of `w` at the positions
`i, i + 1, …, i + m - 1` taken modulo `w.length`; positions start at `0`. A window wraps around
the end of `w` when it reaches it, and may be longer than `w`; every window of the empty list is
empty.

## Sources

- V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets", *Information Processing Letters* 168 (2021), 106085, Section 1 (consecutive symbols of a circular sequence); arXiv:1907.00056.
