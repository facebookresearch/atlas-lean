# Integral divided p-exponential

Fix a prime $p$. Let $\exp_F$ be the compositional inverse of the universal
$p$-typical logarithm over $V\otimes\mathbb Q$. Then

$$
\frac{\exp_F(px)}p\in xV[[x]],
$$

and its linear coefficient is one.

## Proof sketch

Over $V\otimes\mathbb Q$, the compositional inverse of this series is

$$
\frac{\log_F(px)}p=\sum_{r\geq0}p^{p^r-1}\ell_r x^{p^r}.
$$

The denominator bound makes all these coefficients integral, because
$p^r-1\geq r$. The inequality follows by induction from $p\geq2$.
This inverse series starts with $x$. Solving the inverse coefficient
equations successively therefore uses no denominators and constructs a
series in $xV[[x]]$. Uniqueness of compositional inversion in the
rationalization identifies it with $\exp_F(px)/p$.

## Depends on

- [Universal p-typical logarithm coefficients](p-typical-logarithm-coefficients.md)
- [Formal groups over Q-algebras have a unique logarithm](../formal-group-logarithm-rational.md)

## Proof depends on

- [The p-typical logarithm denominator bound](p-typical-logarithm-denominator-bound.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, The final inverse-series argument in Theorem A2.2.3, p. 355.
