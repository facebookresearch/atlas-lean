# Araki polynomial generators and the formal p-series

Fix a prime $p$. For the universal $p$-typical law $F/V$, define $a_0=p$
and recursively define $a_r\in V\otimes\mathbb Q$ for $r\geq1$ by

$$
p\ell_r=\sum_{i=0}^{r}\ell_i a_{r-i}^{p^i}.
$$

Then $a_r\in V$ for every $r$, and $V=\mathbb Z_{(p)}[a_1,a_2,\ldots]$
as a polynomial ring, with $|a_r|=2(p^r-1)$. Moreover,

$$
[p]_F(x)=\mathop{\sum}_{r\geq0}{}^F a_r x^{p^r}.
$$

The displayed sum uses formal-group addition.

## Proof sketch

In the recursion the term with $i=r$ is $p^{p^r}\ell_r$, so $a_r$ is
uniquely determined from lower indices. The logarithm of the displayed
$F$-sum is $p\log_F(x)$, by that recursion. Applying its inverse proves
the formal $p$-series identity over $V\otimes\mathbb Q$.

For integrality, remove the already integral lower terms from $[p]_F$
using the formal inverse and formal addition of $F$. The coefficient in
degree $p^r$ of the resulting integral series is $a_r$. This proves
integrality inductively. In the indecomposable quotient the recurrence
reads

$$
a_r=(p-p^{p^r})\ell_r
=\bigl(1-p^{p^r-1}\bigr)p\ell_r.
$$

The factor in parentheses is a unit in $\mathbb Z_{(p)}$. The integral
Lazard indecomposable calculation identifies $p\ell_r$, up to sign, with
the primitive class in this degree; the split p-typical retract preserves
that class. Hence the $a_r$ generate the indecomposables of $V$. Graded
induction gives generation of $V$, and the rational triangular recurrence
gives polynomial independence.

## Depends on

- [The split p-typical Lazard coefficient map](p-typical-lazard-retract.md)
- [Universal p-typical logarithm coefficients](p-typical-logarithm-coefficients.md)

## Proof depends on

- [The Lazard indecomposables are free of rank one in every weight](../lazard-integral-indecomposables.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Equation A2.2.2, Theorem A2.2.3 and equation A2.2.4, with the integrality and generation proof, pp. 354–355.
