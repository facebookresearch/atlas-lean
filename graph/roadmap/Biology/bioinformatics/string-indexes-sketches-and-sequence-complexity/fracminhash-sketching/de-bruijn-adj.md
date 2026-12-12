# Arc of the complete de Bruijn graph

For words `x y : Fin k → Fin σ` of length $k$ over the
alphabet $\{0, \dots, \sigma - 1\}$, there is an arc from `x` to `y` when $y_i = x_{i+1}$, that is
`y i = x ⟨i + 1, h⟩`, for every index `i` with `h : i + 1 < k`; so $y = x_1 \cdots x_{k-1} a$ for
the letter $a = y_{k-1}$.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Basic definitions (de Bruijn graph of order $k$).
