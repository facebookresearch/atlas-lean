# A-stability and L-stability of a Runge–Kutta method

Let $R$ be the [stability function](stability-function-of-a-runge-kutta-method.md) of a Runge–Kutta method with tableau $(A, b, c)$. Its *stability domain* is the set of $z \in \mathbb{C}$ with $\det(I - zA) \ne 0$ and $|R(z)| \le 1$. The method is

- *A-stable* if the stability domain contains the open left half-plane: $\det(I - zA) \ne 0$ and $|R(z)| \le 1$ for every $z$ with $\operatorname{Re} z < 0$;
- *L-stable* if it is A-stable and $R(z) \to 0$ as $|z| \to \infty$.

For a linear system $y' = Gy$ with diagonalizable $G$ the method gives $y_{n+1} = R(hG)\, y_n$, whose eigenvalues are $R(h\lambda)$ for the eigenvalues $\lambda$ of $G$; an A-stable method therefore keeps the iterates bounded for every step $h > 0$ whenever the eigenvalues of $G$ lie in the open left half-plane. The implicit Euler method, with $R(z) = 1/(1 - z)$, is L-stable. The implicit trapezoidal rule, with $R(z) = (1 + z/2)/(1 - z/2)$, is A-stable but not L-stable: $|R(iy)| = 1$ for real $y$ and $R(z) \to -1$, so stiff components are damped slowly. When $A$ is invertible, an A-stable method is L-stable exactly when $b^{\mathsf T} A^{-1} e = 1$.

These definitions concern Runge–Kutta methods; the stability region of a linear multistep method is defined through the roots of its stability polynomial instead.

## Depends on

- [Runge–Kutta steps on the test equation multiply by a rational stability function](stability-function-of-a-runge-kutta-method.md)

## Proof depends on

## Related topics

- [A-stability](../linear-multistep-methods/absolute-stability-and-a-stability/a-stability.md): the multistep notion.
- [Implicit Euler is A-stable](../linear-multistep-methods/absolute-stability-and-a-stability/implicit-euler-is-a-stable.md)

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.1.1, the stability domain (3.6) and Definition 3.4 (A-stability); Section 3.3 on the trapezoidal rule and Section 3.4, Definition 3.10 (L-stability) and the criterion $b^{\mathsf T} A^{-1} e = 1$ for nonsingular $A$. The source writes the half-plane without saying whether it is open; the open half-plane is used here, and invertibility of $I - zA$ is made part of the definition. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
