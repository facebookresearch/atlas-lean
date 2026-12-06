# Sum-of-squares certificate of nonnegativity

Fix finite lists $P=(p_i)$ of polynomial equations $p_i=0$ and $Q=(q_j)$ of polynomial inequalities $q_j\ge0$ in $\mathbb R[x_1,\ldots,x_n]$. A degree-at-most-$d$ certificate of $r\ge0$ from $(P,Q)$ is a polynomial identity

$$r=\sum_k h_k^2+\sum_j(\sum_k s_{jk}^2)q_j+\sum_i\lambda_i p_i,$$

where every nonzero $h_k^2$, $s_{jk}^2q_j$ and $\lambda_i p_i$ has total degree at most $d$. The sums are finite; the coefficients are real. Boolean equations are available only when included in $P$. This definition does not prescribe an encoding or a computational running time.

## Depends on

Finite real multivariate polynomial rings, polynomial equality and total degree.

## Proof depends on

None.

## Sources

- P. Raghavendra and B. Weitz, [“On the bit complexity of sum-of-squares proofs”](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, Definition 4, p. 80:4. The coefficient magnitude defined after Definition 4 is not by itself the length of a binary encoding of an arbitrary real number.
