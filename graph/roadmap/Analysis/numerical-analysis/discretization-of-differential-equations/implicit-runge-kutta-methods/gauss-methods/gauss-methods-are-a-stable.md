# A-stability of the Gauss methods

For every $s \ge 1$ the [$s$-stage Gauss method](gauss-legendre-runge-kutta-method.md), with tableau $(A, b, c)$, is [A-stable](../a-stability-and-l-stability-of-a-runge-kutta-method.md): for every $z \in \mathbb{C}$ with $\operatorname{Re} z < 0$ the matrix $I - zA$ is invertible and the [stability function](../stability-function-of-a-runge-kutta-method.md) $R(z) = 1 + z\, b^{\mathsf T} (I - zA)^{-1} e$, with $e = (1, \dots, 1)^{\mathsf T}$, satisfies $|R(z)| \le 1$. For $s = 1$, the implicit midpoint rule, $R(z) = (1 + z/2)/(1 - z/2)$.

## Depends on

- [Gauss–Legendre Runge–Kutta method](gauss-legendre-runge-kutta-method.md)
- [A-stability and L-stability of a Runge–Kutta method](../a-stability-and-l-stability-of-a-runge-kutta-method.md)
- [Runge–Kutta steps on the test equation multiply by a rational stability function](../stability-function-of-a-runge-kutta-method.md)

## Proof depends on

- The cited source states the result without proof.

## Related topics

- [Order 2s of the Gauss methods](order-of-the-gauss-methods.md)
- [Consistent explicit Runge–Kutta methods are not A-stable](../explicit-runge-kutta-methods-are-not-a-stable.md)
- [Runge–Kutta methods preserving quadratic invariants](../../geometric-numerical-integration/runge-kutta-methods-preserving-quadratic-invariants.md)

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, p. 39, "Gauss methods": the $s$-stage Gauss methods are A-stable, in the sense of Definition 3.4, p. 32 (the stability domain (3.6) contains the left half-plane), for the stability function of Lemma 3.9, p. 37, given by the formula above. Kressner does not mention the invertibility of $I - zA$; requiring it on the open left half-plane is the convention of the linked A-stability page. The stability function of the implicit midpoint rule is the one on the linked stability-function page. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
