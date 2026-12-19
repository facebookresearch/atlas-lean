# Equal scaled terms at a double root of a trinomial

Let $\alpha<\beta<\gamma$ be real numbers and $a,b,c$ real coefficients with $a>0$, $b<0$ and $c>0$.
For $x>0$ put $Y(x)=ax^\alpha+bx^\beta+cx^\gamma$. Set

$$
A=\frac{a}{\gamma-\beta},\qquad B=\frac{b}{\alpha-\gamma},\qquad C=\frac{c}{\beta-\alpha}.
$$

For $u>0$, the function $Y$ has a zero of order exactly two at $u$ if and only if

$$
A u^\alpha=B u^\beta=C u^\gamma.
$$

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for powers with arbitrary real exponents
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md), for the order of a zero on $(0,\infty)$

## Proof depends on

- [Iterated derivatives of complex powers at nonzero reals](../../../../Analysis/asymptotic-analysis/asymptotic-expansions-of-power-sums/ch7-entry1-iterated-deriv-cpow.md), for the derivative at $u>0$ with real exponent, taking real parts
- [Which positive roots can a sum of real powers have?](positive-root-multiset.md), for the necessary upper bound of two positive roots counted with multiplicity, since the signs are $+,-,+$

## Expansion

Translate the value and first derivative conditions into the two rows of the matrix in §4. Use the multiplicity bound to exclude higher order vanishing.

## Sources

- Alain Albouy and Yanning Fu, [*Some remarks about Descartes’ rule of signs*](https://doi.org/10.4171/EM/262), *Elemente der Mathematik* 69 (2014), no. 4, 186–194, [arXiv:1307.6842v2](https://arxiv.org/abs/1307.6842v2), §§1–2, Proposition 1 and its necessary condition, pp. 2–3; §3, repeated roots, p. 5; §4, proof of Proposition 2, the two-row matrix and the equalities below it, p. 6.
