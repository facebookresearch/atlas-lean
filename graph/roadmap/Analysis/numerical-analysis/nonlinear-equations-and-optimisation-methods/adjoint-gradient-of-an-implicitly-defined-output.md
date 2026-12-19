# Adjoint formula for the gradient of an implicitly defined output

Let $U \subseteq \mathbb{R}^P$ and $W \subseteq \mathbb{R}^M \times \mathbb{R}^P$ be open, let $f : W \to \mathbb{R}^M$ and $g : W \to \mathbb{R}$ be continuously differentiable, and let $x : U \to \mathbb{R}^M$ be continuously differentiable with $(x(p), p) \in W$ and

$$f(x(p), p) = 0 \qquad (p \in U).$$

Here $x$ is the state (for example a discretized PDE solution) determined by the parameters $p$, and $G(p) = g(x(p), p)$ is the output. Write $f_x$, $f_p$ for the $M \times M$ and $M \times P$ Jacobians of $f$, and $g_x$, $g_p$ for the row vectors of partial derivatives of $g$.

**Theorem.** If $f_x(x(p), p)$ is invertible at $p \in U$, let $\lambda \in \mathbb{R}^M$ be the solution of the *adjoint equation*

$$f_x(x(p), p)^{\mathsf T} \lambda = g_x(x(p), p)^{\mathsf T}.$$

Then

$$\frac{dG}{dp}(p) = g_p(x(p), p) - \lambda^{\mathsf T} f_p(x(p), p).$$

For a linear state equation $A(p)\,x = b(p)$, that is $f(x, p) = A(p)x - b(p)$, the adjoint equation is $A(p)^{\mathsf T} \lambda = g_x^{\mathsf T}$ and

$$\frac{dG}{dp} = g_p - \lambda^{\mathsf T} \bigl(A_p\, x - b_p\bigr),$$

where $A_p x$ is the $M \times P$ matrix with columns $(\partial A / \partial p_i)\, x$.

**Proof.** Differentiating $f(x(p), p) = 0$ gives $f_x x_p + f_p = 0$, so $x_p = -f_x^{-1} f_p$, as in the [implicit function theorem](../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md). By the chain rule $\frac{dG}{dp} = g_p + g_x x_p = g_p - (g_x f_x^{-1}) f_p$, and $g_x f_x^{-1} = \lambda^{\mathsf T}$ by the adjoint equation.

The point of the formula is cost: computing $x_p$ directly needs $P$ linear solves with $f_x$, one per parameter, while the adjoint formula needs a single solve with $f_x^{\mathsf T}$, of the same size and conditioning as the linearized state equation, independent of $P$. This is reverse-mode differentiation (backpropagation) of the map $p \mapsto G(p)$. When $f$ is continuously differentiable near $(x_0, p_0)$ with $f(x_0, p_0) = 0$ and $f_x(x_0, p_0)$ invertible, the implicit function theorem supplies such a state map $x$ near $p_0$.

## Depends on

- [Jacobian matrix](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md), for differentiating $f(x(p), p) = 0$ and $G(p) = g(x(p), p)$.

## Sources

- S. G. Johnson, *Notes on adjoint methods for 18.335*, MIT, created 2006, updated April 30, 2021, <https://math.mit.edu/~stevenj/18.336/adjoint.pdf>: §2 (Linear equations), the adjoint equation (1) and the gradient formula for $Ax = b$; §3 (Nonlinear equations), the adjoint equation (2) and the gradient formula (3); §1 on the cost comparison and the relation to backpropagation and reverse-mode differentiation.
