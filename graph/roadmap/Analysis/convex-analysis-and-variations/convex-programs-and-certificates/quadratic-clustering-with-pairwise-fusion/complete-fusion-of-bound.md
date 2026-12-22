# Complete Fusion of bound

Let $I$ be finite, $a_i>0$, $y_i\in\mathbb R$, $w_{ij}\ge0$ and $\lambda\ge0$. Fix a
center $k\in I$ and $c\in\mathbb R$ with $c\sum_i a_i=\sum_i a_i y_i$. If
$|a_i(c-y_i)|\le\lambda w_{ik}/2$ for every $i\ne k$, then a vector $x$ globally minimizes
`quadraticObjective` if and only if $x_i=c$ for every $i$. The sufficient bound uses the
weights directed from $i$ to $k$; it does not require symmetry or constrain the other edges
beyond nonnegativity.

## Sources

- E. C. Chi and K. Lange, “Splitting Methods for Convex Clustering”, Proposition 2.2 (<https://doi.org/10.1080/10618600.2014.948181>), gives the related connected-graph fusion result with unit precisions. The displayed one-center bound is a sufficient condition derived here, not the threshold stated in that proposition.
