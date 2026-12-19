# Exponential stability of linear differential equations

Let $A$ be a real $n \times n$ matrix and fix any norm on $\mathbb{R}^n$. The following are equivalent:

1. $A$ is [Hurwitz](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-hurwitz.md): every complex eigenvalue of $A$ has negative real part;
2. there are $M, c > 0$ with $\|e^{tA} v\| \le M e^{-ct} \|v\|$ for all $t \ge 0$ and $v \in \mathbb{R}^n$;
3. every solution $\xi : [0, \infty) \to \mathbb{R}^n$ of $\dot \xi = A \xi$ (with the right derivative at $0$) satisfies $\xi(t) \to 0$ as $t \to \infty$.

Condition 2 does not depend on the norm.

## Remarks

**The source's claims beyond the statement above.** E. D. Sontag (*Mathematical Control Theory*, 2nd ed. (1998), Proposition C.5.1, p. 491) works with a matrix $A$ of size $n \times n$, either real or complex. Part 1 of the proposition, with display (C.28) (ibid., p. 491): every solution, real if $A$ is real and complex if $A$ is complex, of

$$\dot\xi(t) = A\xi(t)$$

has

$$\xi(t) \to 0 \text{ as } t \to \infty$$

exactly when every eigenvalue of $A$ has negative real part.

## Background

- [Asymptotic stability of linear ODEs with eigenvalues in the open left half-plane](../lyapunov-s-indirect-method/linear-ode-asymptotic-stability.md): the implication 1 $\Rightarrow$ 3 in the maximum norm.
- [Exponential stability of linear difference equations](asymptotic-stability-linear-difference-equations.md): the discrete-time counterpart.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Appendix C.5: Proposition C.5.1, part 1, with its proof (the eigenvector computation $\|e^{tA} v\| = e^{at} \|v\|$ for an eigenvalue of real part $a$), and Definition C.5.2 (pp. 491–492).
