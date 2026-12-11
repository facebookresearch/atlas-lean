# Real sinusoidal forcing from one complex response

Suppose $P$ has real coefficients and $p$ is a real polynomial. Put $\beta=\lambda+i\omega$ with $\lambda,\omega\in\mathbb R$. If $q(t)e^{\beta t}$ is a complex particular solution with forcing $p(t)e^{\beta t}$, its real and imaginary parts are particular solutions for the respective real forcings

$$p(t)e^{\lambda t}\cos(\omega t),\qquad p(t)e^{\lambda t}\sin(\omega t).$$

For a finite real linear combination of these forcings, one can take the same linear combination of the corresponding particular solutions. This gives a response, not a claim about which real polynomial coefficient attains a particular degree.

## Depends on

- [Characteristic polynomial at the driving exponent](characteristic-polynomial-at-the-driving-exponent.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Exact degree of a polynomial–exponential response](exact-degree-of-a-polynomial-exponential-response.md)
- [Identities of planar rotation matrices](../../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the scalar identity used here is (3.37)–(3.38), p. 67; this link also realizes it by applying a rotation to $1$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=87), AMS Graduate Studies in Mathematics 140, §3.3, p. 76, paragraph after Lemma 3.8 on real and imaginary parts and linear combinations; exponential and trigonometric conventions in §3.2, (3.37)–(3.38), p. 67.
