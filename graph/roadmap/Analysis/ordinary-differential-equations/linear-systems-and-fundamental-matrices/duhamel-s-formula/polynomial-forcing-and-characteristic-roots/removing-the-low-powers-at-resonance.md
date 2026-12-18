# Removing the low powers at resonance

Suppose $\beta$ is a root of the characteristic polynomial $P$ with multiplicity $a\ge1$. For a nonzero polynomial $p$ of degree $d$, a particular solution to $P(D)x=p(t)e^{\beta t}$ can be chosen as

$$x_p(t)=t^a h(t)e^{\beta t},\qquad \deg h=d.$$

Equivalently, the polynomial multiplying the exponential has zero coefficients of $1,t,\ldots,t^{a-1}$. These coefficients can be removed because the corresponding functions $t^ke^{\beta t}$ are homogeneous solutions; the normalization is a choice, not a requirement on every particular solution.

## Depends on

- [Characteristic polynomial at the driving exponent](characteristic-polynomial-at-the-driving-exponent.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Scalar homogeneous modes by root multiplicity](scalar-homogeneous-modes-by-root-multiplicity.md)
- [Exact degree of a polynomial–exponential response](exact-degree-of-a-polynomial-exponential-response.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=87), AMS Graduate Studies in Mathematics 140, §3.3, first remark after Lemma 3.8, p. 76, referring to the homogeneous modes (3.54) of Theorem 3.7, p. 75.
