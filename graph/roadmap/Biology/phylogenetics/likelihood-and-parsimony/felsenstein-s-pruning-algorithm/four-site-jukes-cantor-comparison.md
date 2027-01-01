# A certified four-site Jukes–Cantor comparison

In taxon order $(a,b,c)$ take the four independent alignment columns, in order,

$$
(A,A,C),\quad (G,G,T),\quad (C,C,C),\quad (T,G,A).
$$

Let $T_1=((a,b),c)$ and $T_2=((a,c),b)$ be rooted binary trees, with length $3/16$ on
every edge of each tree. Use the unit-rate Jukes–Cantor model with a uniform root base.
Write $L_s(T)$ for the site likelihood and $\ell(T)=\sum_{s=1}^4\log L_s(T)$ for the
natural log-likelihood.

For the rational pruning bounds with $n=8$ on every edge and the rounded log-likelihood
enclosure with polynomial degree $N=12$ and precision $p=12$ bits, the error bound $D$ is
at most $1/8$ for each tree. The intervals with radius $R=1/8$ are

$$
\ell(T_1)\in[-2065/128,-2033/128],\qquad
\ell(T_2)\in[-2227/128,-2195/128].
$$

The disjoint-interval rule selects $T_1$, and the alignment likelihood on $T_1$ is strictly
higher than on $T_2$.

## Depends on

- [Rational pruning bounds for Jukes–Cantor site likelihoods](rational-jukes-cantor-pruning-bounds.md)
- [Rounded log-likelihood enclosure from site intervals](rounded-log-likelihood-from-site-intervals.md)
- [Likelihood comparison by disjoint log-likelihood intervals](disjoint-log-likelihood-intervals.md)

## Proof depends on

- [The site likelihood by pruning](likelihood-eq-sum-prune.md)
- [Round to nearest, ties to even](../../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/fl.md)

## Expansion

- Source check: compare the pruning and rounding conventions with Felsenstein (1981), pp. 368–376, and Higham (2002), ch. 2, respectively.

## Sources

- J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, Journal of Molecular Evolution 17 (1981), 368–376 (pruning convention).
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), ch. 2 (floating-point model). The example and its numerical bounds are derived here.
