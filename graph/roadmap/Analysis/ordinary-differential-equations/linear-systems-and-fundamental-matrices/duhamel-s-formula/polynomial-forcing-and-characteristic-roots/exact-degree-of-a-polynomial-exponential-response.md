# Exact degree of a polynomial–exponential response

For a nonzero complex polynomial $p$ of degree $d$ and a complex number $\beta$, consider

$$P(D)x(t)=p(t)e^{\beta t}.$$

There is a particular solution $x_p(t)=q(t)e^{\beta t}$ with $q$ a polynomial of degree **exactly** $d+a$, where $a$ is the multiplicity of $\beta$ in $P$. Away from a characteristic root the degree stays $d$; at a root of multiplicity $a>0$ it increases by $a$. No initial conditions are imposed on this particular solution.

## Depends on

- [Characteristic polynomial at the driving exponent](characteristic-polynomial-at-the-driving-exponent.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Duhamel's formula (variation of constants)](../../../duhamel-variation-of-constants.md): apply the scalar first-order formula successively to the factors $D-\alpha_j$ as in the source’s hint.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Expansion

Supply the factor-by-factor integration and induction posed as an exercise in Problem 3.22, p. 80, using its hint on the degree of an antiderivative of a polynomial times an exponential.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=87), AMS Graduate Studies in Mathematics 140, §3.3, Lemma 3.8, p. 76, states both exact degree formulas for (3.56). The factorization proof, first at order two and then by induction, is posed as an exercise in Problem 3.22, p. 80; the problem gives the first-order integration hint.
