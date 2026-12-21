# Shallow ridge-network class with a fixed number of units

Fix integers $q,M\ge 1$ and an activation function $\sigma:\mathbb R\to\mathbb R$. Let $S_{M,q}(\sigma)$ be the class of functions $g:\mathbb R^q\to\mathbb R$ of the form

$$
g(x)=\sum_{j=1}^{M}a_j\,\sigma\!\left(\sum_{i=1}^{q}w_{j,i}x_i+b_j\right),
$$

where all $a_j$, $b_j$, and $w_{j,i}$ are real. Each summand is one hidden unit; zero output coefficients are allowed.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, “Why and when can deep-but not shallow-networks avoid the curse of dimensionality: a review,” International Journal of Automation and Computing 14(5) (2017), 503–519, doi:10.1007/s11633-017-1054-2, Section 3.2, definition of the shallow network class.
