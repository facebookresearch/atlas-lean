# Least-rotation scan loop

For $k \ne 0$ and a word `x` of length $k$ over `Fin σ`,
`scanLoop x f j i` runs at most `f` iterations of `scanStep x`, starting at position `j` with
counter `i`; after an iteration that returns `Sum.inr i'` it goes on at position `j + 1` with
counter `i'`. It returns the pair of the answer, which is the `Bool` of the first `Sum.inl` or
`false` once the `f` iterations are used up, and the number of iterations executed.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1, lines 10–15.
