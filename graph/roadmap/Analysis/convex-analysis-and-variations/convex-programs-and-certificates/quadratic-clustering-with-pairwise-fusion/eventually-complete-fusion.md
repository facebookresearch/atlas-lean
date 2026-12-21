# Eventually complete Fusion

Let $I$ be finite, $a_i>0$, $y_i\in\mathbb R$ and $w_{ij}\ge0$. If there is a center
$k\in I$ with $w_{ik}>0$ for every $i\ne k$, there exists $L\ge0$ such that for every
$\lambda\ge L$ and every $x\in\mathbb R^I$, $x$ globally minimizes `quadraticObjective` if
and only if $x_i=(\sum_j a_j y_j)/(\sum_j a_j)$ for every $i$. The star hypothesis suffices;
no positive lower bound is required for edges not directed into $k$.

## Sources

- E. C. Chi and K. Lange, “Splitting Methods for Convex Clustering”, Proposition 2.2 (<https://doi.org/10.1080/10618600.2014.948181>), proves eventual fusion for connected graphs with unit fidelity weights. Here the positive star suffices even with unequal precisions.
