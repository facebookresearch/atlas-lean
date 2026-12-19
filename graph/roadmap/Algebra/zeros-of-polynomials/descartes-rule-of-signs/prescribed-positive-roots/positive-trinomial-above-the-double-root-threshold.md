# When is a trinomial with a negative middle coefficient positive?

Take real numbers $\alpha<\beta<\gamma$ and real coefficients $a>0$, $b<0$, $c>0$. On the positive half-line consider

$$Y(x)=ax^\alpha+bx^\beta+cx^\gamma.$$

Scale the coefficients by the gaps between the other two exponents:

$$A=\frac{a}{\gamma-\beta},\qquad B=\frac{b}{\alpha-\gamma},\qquad C=\frac{c}{\beta-\alpha}.$$

All three bases are positive. Then $Y(x)>0$ for every $x>0$ if and only if

$$A^{\gamma-\beta} B^{\alpha-\gamma} C^{\beta-\alpha}>1.$$

The exponent of $B$ is negative. Equality corresponds to a double root on $(0,\infty)$ and does not give strict positivity.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for powers with arbitrary real exponents
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md), for the order of a zero on $(0,\infty)$

## Proof depends on

- [Threshold and location of a positive double root of a trinomial](double-root-threshold-and-location.md), for the equality case and the point at which to compare middle coefficients
- [Which positive roots can a sum of real powers have?](positive-root-multiset.md), for the necessary upper bound of two positive roots counted with multiplicity, since the signs are $+,-,+$
- [Real powers of a positive number are positive](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md), for real powers of positive bases
- [Real powers with a nonpositive exponent reverse the order](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow-of-nonpos.md), for the weak order reversal in the base $B$
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for maintaining the sign on either side of the double root

## Expansion

Separate the double-root case from the strict inequality. Compare the function and the threshold product as $b$ varies with $a,c$ fixed, using strict order reversal for the negative exponent $\alpha-\gamma$ (`Real.strictAntiOn_rpow_Ioi_of_exponent_neg`).

## Related results

- [Positive roots counted with multiplicity are bounded by coefficient sign variation](../positive-roots-and-sign-variations/positive-root-count.md), a bound for ordinary polynomials rather than a positivity test for given coefficients.

## Sources

- Alain Albouy and Yanning Fu, [*Some remarks about Descartes’ rule of signs*](https://doi.org/10.4171/EM/262), *Elemente der Mathematik* 69 (2014), no. 4, 186–194, [arXiv:1307.6842v2](https://arxiv.org/abs/1307.6842v2), §1, (1) and Proposition 1, p. 2; §2, pp. 2–3, for the root bound and endpoint signs; §4, Proposition 2, p. 5, and its proof, p. 6, for the strict test and equality case.
