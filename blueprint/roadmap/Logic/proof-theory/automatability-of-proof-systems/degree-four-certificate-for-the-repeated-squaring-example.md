# A small degree-four certificate for O’Donnell’s non-Boolean example

For the equations and box constraints of the [repeated-squaring instance](sos-bit-complexity.md), $p_n=\sum_i x_i-2y_1$ has an explicit certificate of nonnegativity of degree **at most** four and polynomial bit length. In fact the witness below uses terms of total degree at most three in the equality-multiplier convention. With $e_i=x_i^2-x_i$ and $f_i=2x_i y_i-y_i$, expand

$$p_n=\sum_i x_i^2-\sum_i e_i-2(2x_1-1)f_1+8y_1 e_1.$$

There are $O(n)$ explicitly listed terms, with bounded integer coefficients and variable indices writable in $O(\log(n+1))$ bits each. No Boolean equation for $y_i$ is used. This is an upper bound for one certificate of $p_n\ge0$, not a bound on every representation or a result about all explicitly bounded inputs.

## Depends on

- [Sum-of-squares certificate of nonnegativity](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) and the displayed polynomial system (K) of O’Donnell, §2.

## Proof depends on

- The polynomial identity $(2x-1)(2xy-y)-4y(x^2-x)=y$, verified by expansion. The remaining equality multiples replace $x_i^2$ by $x_i$.

## Sources

- P. Raghavendra and B. Weitz, [“On the bit complexity of sum-of-squares proofs”](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, §1.1 p. 80:3 and the opening of §5 pp. 80:9–10, for the small degree-four certificate in the earlier example. The explicit identity above supplies a witness; it is not attributed verbatim to that paper.
- R. O’Donnell, [“SOS is not obviously automatizable, even approximately”](https://doi.org/10.4230/LIPIcs.ITCS.2017.59), ITCS 2017, §2, system (K) and the objective $p_n$.
