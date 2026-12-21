# When is a trinomial with a negative middle coefficient positive?

Take real numbers $\alpha<\beta<\gamma$ and real coefficients $a>0$, $b<0$, $c>0$. On the positive half-line consider

$$Y(x)=ax^\alpha+bx^\beta+cx^\gamma.$$

Scale the coefficients by the gaps between the other two exponents:

$$A=\frac{a}{\gamma-\beta},\qquad B=\frac{b}{\alpha-\gamma},\qquad C=\frac{c}{\beta-\alpha}.$$

All three bases are positive. Then $Y(x)>0$ for every $x>0$ if and only if

$$A^{\gamma-\beta} B^{\alpha-\gamma} C^{\beta-\alpha}>1.$$

The exponent of $B$ is negative. Equality corresponds to a double root on $(0,\infty)$ and does not give strict positivity.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for powers with arbitrary real exponents.
- [Real powers of a positive number are positive](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md), since the input and each of the three scaled coefficients are positive.

## Proof depends on

- [Which positive roots can a sum of real powers have?](positive-root-multiset.md), for the repeated-root construction in the proof of Proposition 1 (§3), as used in §4. Here the coefficients are given; the existence of some coefficients with the same signs is not itself the positivity test.
- [Iterated derivatives of complex powers at nonzero reals](../../../../Analysis/asymptotic-analysis/asymptotic-expansions-of-series-and-integrals/asymptotic-expansions-of-power-sums/ch7-entry1-iterated-deriv-cpow.md), for the value and first-derivative conditions at a double root $u>0$. The computation after Proposition 2, p. 5, writes these conditions as $A u^\alpha=B u^\beta=C u^\gamma$.
- [Real power with a product exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md), for eliminating $u$ from those equalities to obtain the threshold product in §4, p. 5.
- Monotonicity in $b$ (see PR Notes), using `Real.strictAntiOn_rpow_Ioi_of_exponent_neg`: the product increases strictly with $b$, so the strict inequality selects the positive side.

## Expansion

Formalize Proposition 2 with the three positive bases above. Separate the double-root equality from the strict inequality and retain the domain $x>0$.

## Related results

- [Positive roots counted with multiplicity are bounded by coefficient sign variation](https://github.com/facebookresearch/atlas-lean/blob/efdb7e458edf03565a2382871aef4b2be3a3833e/graph/roadmap/Algebra/zeros-of-polynomials/descartes-rule-of-signs/positive-root-count.md), a bound on the number of positive roots for ordinary polynomials, rather than a test on the given coefficients.

## Sources

- Alain Albouy and Yanning Fu, [*Some remarks about Descartes’ rule of signs*](https://doi.org/10.4171/EM/262), *Elemente der Mathematik* **69** (2014), no. 4, 186–194. Locators refer to [arXiv:1307.6842v1](https://arxiv.org/abs/1307.6842v1): §4, Proposition 2, p. 5, and the double-root computation on that page.
