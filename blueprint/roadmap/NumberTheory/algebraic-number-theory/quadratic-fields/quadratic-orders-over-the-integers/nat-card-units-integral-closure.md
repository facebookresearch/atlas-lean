# Units of the ring of integers of an imaginary quadratic field

Let $K$ be an imaginary
quadratic field: $[K : \mathbb{Q}] = 2$ and $K$ has no real places (`NumberField.IsTotallyComplex`).
Then the unit group $\mathcal{O}_K^\times$ of its ring of integers (`integralClosure ℤ K`) is
finite of order $2$, $4$ or $6$.

K. Conrad, *Dirichlet's unit theorem*, Example 2.2 (p. 2): the unit group of an order is finite if
and only if $K$ is $\mathbb{Q}$ or imaginary quadratic, and "the unit group of each order in an
imaginary quadratic field is $\{\pm 1\}$ except for the maximal orders $\mathbb{Z}[i]$ and
$\mathbb{Z}[\zeta_3]$, whose units groups have size 4 and 6". The Lean statement does not say
which fields have $4$ or $6$ units.
