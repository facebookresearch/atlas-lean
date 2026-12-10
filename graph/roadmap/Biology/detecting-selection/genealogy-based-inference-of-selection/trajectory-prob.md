# Weight of a trajectory

For a trajectory chain $c$ and states $x = (x_0, \dots, x_n)$ in
the $n + 1$ epochs, the weight
$P(X = x \mid s) = \mathrm{init}(x_0) \prod_{i < n} \mathrm{trans}_i(x_i, x_{i+1})$
(`pathWeight` of the chain), a probability when `init` and each `trans i y` are probability
vectors.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (9) ($P(X = x \mid s)$).
