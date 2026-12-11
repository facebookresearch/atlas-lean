# One iteration of the least-rotation scan

Let $k \ne 0$, let `x` be a word of length $k$
over `Fin σ`, and write $x_n$ for the letter `x (Fin.ofNat k n)`, the index $n$ taken modulo $k$.
For a position `j` and a counter `i`, the step returns `Sum.inl false` when $x_j < x_i$. Otherwise
let $i' = 0$ when $x_i < x_j$ and $i' = i + 1$ when not; the step returns `Sum.inl true` when
$k - 1 \le j$ and $i' \bmod k = 0$, and `Sum.inr i'` in the remaining case.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1, lines 11–14.
