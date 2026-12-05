# The p-typical logarithm denominator bound

Fix a prime $p$. For the universal $p$-typical logarithm coefficients,
$p^r\ell_r\in V$ for every $r\geq0$.

## Proof sketch

The case $r=0$ is $\ell_0=1$. For $r>0$, isolate the term with $i=r$
in the Araki recurrence:

$$
p\bigl(1-p^{p^r-1}\bigr)\ell_r
=\sum_{i=0}^{r-1}\ell_i a_{r-i}^{p^i}.
$$

The factor $1-p^{p^r-1}$ is a unit of $\mathbb Z_{(p)}$. Multiply by
$p^{r-1}$. Each $p^{r-1}\ell_i$ on the right is integral by induction,
since $i\leq r-1$; the $a_j$ are integral as well. Division by the indicated
unit gives $p^r\ell_r\in V$.

## Depends on

- [Universal p-typical logarithm coefficients](p-typical-logarithm-coefficients.md)

## Proof depends on

- [Araki polynomial generators and the formal p-series](araki-p-series-coefficients.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, The denominator observation in the proof of Theorem A2.2.3, p. 355, using A2.2.2.
