# Explicit Runge–Kutta methods are not A-stable

Let $(A, b, c)$ be the tableau of an explicit $s$-stage Runge–Kutta method, so that $A$ is strictly lower triangular, and suppose $b_1 + \dots + b_s = 1$. Then its [stability function](stability-function-of-a-runge-kutta-method.md) is a polynomial $R(z) = 1 + z + \sum_{k=2}^{s} (b^{\mathsf T} A^{k-1} e)\, z^k$ of degree between $1$ and $s$, its stability domain $\{z \in \mathbb{C} : |R(z)| \le 1\}$ is compact, and the method is not [A-stable](a-stability-and-l-stability-of-a-runge-kutta-method.md). Consequently, for a linear system $y' = Gy$ whose matrix has an eigenvalue $\lambda$ with $\operatorname{Re}\lambda < 0$, there is a step $h_c > 0$ such that $h\lambda$ lies outside the stability domain for all $h > h_c$.

The hypothesis $\sum_i b_i = 1$ cannot be dropped: with $b = 0$ the stability function is the constant $1$.

For the proof, $(I - zA)^{-1} = \sum_{k=0}^{s-1} z^k A^k$ because $A^s = 0$, so $R(z) = 1 + \sum_{k \ge 1} z^k\, b^{\mathsf T} A^{k-1} e$, whose coefficient of $z$ is $b^{\mathsf T} e = 1$; a nonconstant polynomial tends to infinity in modulus.

## Depends on

- [A-stability and L-stability of a Runge–Kutta method](a-stability-and-l-stability-of-a-runge-kutta-method.md)
- [Runge–Kutta steps on the test equation multiply by a rational stability function](stability-function-of-a-runge-kutta-method.md)

## Proof depends on

## Related topics

- [No explicit linear multistep method is A-stable](../linear-multistep-methods/absolute-stability-and-a-stability/no-explicit-a-stable-linear-multistep-method.md): the multistep analogue.
- [Explicit Euler steps can destabilize a stable linear equation](../euler-method/explicit-euler-steps-can-destabilize-a-stable-linear-equation.md): the one-stage case on the real axis.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.1.1, Lemma 3.5 and its proof (the stability function of an explicit method is a polynomial of degree at least one, so the stability domain is bounded) and the critical step size (3.7). The consistency hypothesis, which makes the degree at least one, is stated explicitly here. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
