# Operation count of Algorithm 1

For $k \ne 0$, a word `x` of length $k$ over `Fin σ` and
$x' =$ `rotateRight x`, `mdsMembershipCost x` is $4k$, one unit for each of the $k$ sine values of
line 1, the $k$ letters of $x'$ in line 3 and the $k$ terms of each of the sums in lines 2 and 4,
plus the number `(lexScan x).2` of loop iterations in the case $I(x) = 0$ and $I(x') = 0$.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Decycling-set-based minimizer orders, Proposition 1 and its proof.
