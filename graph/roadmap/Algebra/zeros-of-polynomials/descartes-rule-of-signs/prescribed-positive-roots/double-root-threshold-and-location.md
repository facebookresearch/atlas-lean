# Threshold and location of a positive double root of a trinomial

Let $\alpha<\beta<\gamma$ be real numbers and $a,b,c$ real coefficients with $a>0$, $b<0$ and $c>0$.
For $x>0$ put $Y(x)=ax^\alpha+bx^\beta+cx^\gamma$. Set

$$
A=\frac{a}{\gamma-\beta},\qquad B=\frac{b}{\alpha-\gamma},\qquad C=\frac{c}{\beta-\alpha}.
$$

There is a double root of $Y$ on $(0,\infty)$ if and only if

$$
A^{\gamma-\beta}B^{\alpha-\gamma}C^{\beta-\alpha}=1.
$$

In that case its location is

$$
u=\left(\frac{C}{B}\right)^{1/(\beta-\gamma)}
 =\left(\frac{A}{C}\right)^{1/(\gamma-\alpha)}
 =\left(\frac{B}{A}\right)^{1/(\alpha-\beta)}.
$$

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for powers with arbitrary real exponents
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md), for the order of a zero on $(0,\infty)$

## Proof depends on

- [Equal scaled terms at a double root of a trinomial](equal-scaled-terms-at-a-double-root.md), for the criterion at a prescribed point
- [Real powers of a positive number are positive](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md), for real powers of positive bases
- [Real power with a product exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md), for raising a power to the reciprocal of a nonzero exponent gap
- [Real power of a product](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/mul-rpow.md), for powers of products of the scaled terms
- [Real power with a negated exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-neg.md), for reciprocals

## Expansion

Eliminate the common positive argument from the three scaled terms. For the converse, verify that the three scaled terms agree at the stated point under the product condition.

## Sources

- Alain Albouy and Yanning Fu, [*Some remarks about Descartes’ rule of signs*](https://doi.org/10.4171/EM/262), *Elemente der Mathematik* 69 (2014), no. 4, 186–194, [arXiv:1307.6842v2](https://arxiv.org/abs/1307.6842v2), §4, Proposition 2, p. 5, and its proof, p. 6, from the definitions of $A,B,C$ to the three expressions for the root.
