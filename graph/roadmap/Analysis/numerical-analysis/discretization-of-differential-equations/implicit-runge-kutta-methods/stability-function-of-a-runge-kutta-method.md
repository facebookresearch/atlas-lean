# Runge–Kutta steps on the test equation multiply by a rational stability function

Let $(A, b, c)$ be the tableau of an $s$-stage [Runge–Kutta method](runge-kutta-method.md), $e = (1, \dots, 1)^{\mathsf T}$, and for $z \in \mathbb{C}$ with $\det(I - zA) \ne 0$ put

$$R(z) = 1 + z\, b^{\mathsf T} (I - zA)^{-1} e .$$

1. **The test equation.** Let $\lambda \in \mathbb{C}$ and $h \in \mathbb{R}$ with $\det(I - h\lambda A) \ne 0$. Applied to $y' = \lambda y$ on $\mathbb{C}$ with initial state $y_0$, the stage equations have exactly one solution, and the step is $y_1 = R(h\lambda)\, y_0$.

2. **Rational form.** $R$ is a rational function, $R(z) = P(z)/\det(I - zA)$ with a real polynomial $P$ of degree at most $s$; every pole is a point $z$ for which $1/z$ is an eigenvalue of $A$, though not every such point need be a pole, since factors of $P$ and $\det(I - zA)$ may cancel. If $A$ is strictly lower triangular, $R$ is a polynomial of degree at most $s$.

3. **Behavior at infinity.** If $A$ is invertible, $R(z) \to 1 - b^{\mathsf T} A^{-1} e$ as $|z| \to \infty$.

$R$ is the *stability function* of the method. For the implicit Euler method $R(z) = 1/(1 - z)$, for the implicit trapezoidal rule and the implicit midpoint rule $R(z) = (1 + z/2)/(1 - z/2)$, and for the classical fourth-order method $R(z) = 1 + z + z^2/2 + z^3/6 + z^4/24$.

For part 1, the stage equations read $g = y_0 e + h\lambda A g$, so $g = y_0 (I - h\lambda A)^{-1} e$ and $y_1 = y_0 + h\lambda\, b^{\mathsf T} g$. For part 2, Cramer's rule writes each entry of $(I - zA)^{-1}e$ as a polynomial of degree at most $s - 1$ divided by $\det(I - zA)$; the matrix determinant lemma gives the closed form $P(z) = \det(I - zA + z\, e\, b^{\mathsf T})$. For part 3, $z(I - zA)^{-1} = -A^{-1}(I - z^{-1}A^{-1})^{-1} \to -A^{-1}$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](runge-kutta-method.md)

## Proof depends on

- [Multiplicative matrix determinant lemma for invertible matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/matrix-determinant-lemma/det-add-vec-mul-vec-of-is-unit-det.md)

## Related topics

- [Stability function of the classical RK4 method](../runge-kutta-methods/rk4-stability.md): the explicit case for one tableau.
- [Absolute stability of a linear multistep method](../linear-multistep-methods/absolute-stability-and-a-stability/absolute-stability.md): the stability polynomial that plays the same part for multistep methods.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.1 (equation (3.4): explicit methods give a polynomial), Section 3.2, Lemma 3.9 and its proof (the formula for $R$ and its rationality), and Section 3.4 (the value $S(\infty) = 1 - b^{\mathsf T} A^{-1} e$ for nonsingular $A$). <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.3: Theorem 2.14 (the stability function is a rational function whose numerator and denominator have degree at most $s$, with poles only where $1/z$ is an eigenvalue of $A$, and a polynomial for an explicit scheme) and its proof by Cramer's rule, and Theorem 2.15 (the scheme is well defined for the test equation when $1/(h\lambda)$ is not an eigenvalue of $A$, and gives $y_k = R(h\lambda)^k$). <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of Oxford, version of 2 March 2022, Section 2.5: the polynomials $1 + \bar h + \dots + \bar h^R/R!$ for explicit methods of $R \le 4$ stages and order $R$. <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
