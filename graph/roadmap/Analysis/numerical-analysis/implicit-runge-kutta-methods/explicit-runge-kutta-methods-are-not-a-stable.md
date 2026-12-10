# Consistent explicit Runge–Kutta methods are not A-stable

Let $(A, b, c)$ be the tableau of an explicit $s$-stage Runge–Kutta method, so that $A$ is strictly lower triangular, and suppose $b_1 + \dots + b_s = 1$. Then, with $e = (1, \dots, 1)^{\mathsf T}$, its [stability function](stability-function-of-a-runge-kutta-method.md) is a polynomial $R(z) = 1 + z + \sum_{k=2}^{s} (b^{\mathsf T} A^{k-1} e)\, z^k$ of degree between $1$ and $s$, its stability domain $\{z \in \mathbb{C} : |R(z)| \le 1\}$ is compact, and the method is not [A-stable](a-stability-and-l-stability-of-a-runge-kutta-method.md). Consequently, for a linear system $y' = Gy$ whose matrix has an eigenvalue $\lambda \ne 0$, $h\lambda$ lies outside the stability domain for all sufficiently large steps $h > 0$, so the step size is restricted.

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

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.1.1, p. 32, Lemma 3.5 ("The stability domain $\mathcal S$ of any explicit Runge–Kutta method is compact") and its proof, which uses that the stability function is a polynomial of degree at least one, and the remark after it that a compact stability domain restricts the step size; Section 3.2, Lemma 3.9 (the formula for the stability function), which with $A^s = 0$ gives the polynomial above. The consistency hypothesis, which makes the degree at least one, is stated explicitly here. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.3, Theorem 2.14 and its proof, (2.9): for an explicit scheme $(I - zA)^{-1} = I + zA + \dots + z^{s-1}A^{s-1}$ and the stability function is a polynomial of degree at most $s$. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
