# Integral Hazewinkel logarithm generators

Fix a prime $p$. For the universal $p$-typical law, recursively define
$w_r\in V\otimes\mathbb Q$ by

$$
p\ell_r=\sum_{i=0}^{r-1}\ell_i w_{r-i}^{p^i},\qquad r\geq1.
$$

Then $w_r\in V$, $V=\mathbb Z_{(p)}[w_1,w_2,\ldots]$ as a polynomial
ring, and $w_r\equiv a_r\pmod{pV}$, where $a_r$ is the Araki generator.
The homological degree of $w_r$ is $2(p^r-1)$.

## Proof sketch

The recurrence determines $w_r$ from lower indices and yields

$$
\mathop{\sum}_{r>0}{}^F w_rx^{p^r}
=[p]_F(x)-_F\exp_F(px)
$$

after applying the logarithm. Both series on the right are integral,
the second by the divided-exponential result. Remove the lower integral
$F$-summands in succession and take the coefficient of $x^{p^r}$ to prove
$w_r\in V$ inductively. Since $\exp_F(px)$ is divisible by $p$ as an
ordinary series, the same identity modulo $p$ and the Araki $p$-series
give equality of the two positive $F$-sums modulo $p$. Successive removal
of their lower terms gives $w_r\equiv a_r\pmod{pV}$.

On each indecomposable component the coefficient of $w_r$ relative to
$a_r$ is therefore a unit in $\mathbb Z_{(p)}$. Graded induction gives
generation of $V$. The rational logarithm recurrence is triangular, so
these generators are algebraically independent.

## Depends on

- [The split p-typical Lazard coefficient map](p-typical-lazard-retract.md)
- [Universal p-typical logarithm coefficients](p-typical-logarithm-coefficients.md)
- [Araki polynomial generators and the formal p-series](araki-p-series-coefficients.md)

## Proof depends on

- [Integral divided p-exponential](divided-p-exponential-integrality.md)
- [The Lazard indecomposables are free of rank one in every weight](../lazard-integral-indecomposables.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Equation A2.2.1 and Theorem A2.2.3, including its integral and congruence proof, pp. 353–355.
