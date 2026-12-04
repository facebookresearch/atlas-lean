# Membership test of Algorithm 1

For $k \ne 0$, a word `x` of length $k$ over `Fin σ` and
$x' =$ `rotateRight x`, `mdsMembership x` is `true` exactly when $I(x') \le 0$ in the case
$I(x) > 0$ (lines 5–6), is `(lexScan x).1` in the case $I(x) = 0$ and $I(x') = 0$ (lines 7–14), and
is `false` in every other case (line 15).

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1.
