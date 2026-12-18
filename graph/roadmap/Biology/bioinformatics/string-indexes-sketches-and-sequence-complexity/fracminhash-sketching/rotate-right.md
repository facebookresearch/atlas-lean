# Clockwise rotation of a word

For $k \ne 0$ (the instance `NeZero k`), `rotateRight x` is
the word $x' = x_{k-1} x_0 \cdots x_{k-2}$: its letter at `i` is `x (i - 1)`, with the index
arithmetic of `Fin k`, that is, modulo $k$.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1, line 3.
