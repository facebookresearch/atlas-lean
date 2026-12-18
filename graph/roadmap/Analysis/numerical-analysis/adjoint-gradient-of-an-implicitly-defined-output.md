# Adjoint formula for the gradient of an implicitly defined output

Let $M$ and $P$ be nonnegative integers, let $U \subseteq \mathbb{R}^P$ and $W \subseteq \mathbb{R}^M \times \mathbb{R}^P$ be open, let $f : \mathbb{R}^M \times \mathbb{R}^P \to \mathbb{R}^M$ and $g : \mathbb{R}^M \times \mathbb{R}^P \to \mathbb{R}$ be continuously differentiable on $W$, and let $x : \mathbb{R}^P \to \mathbb{R}^M$ be continuously differentiable on $U$, with $(x(q), q) \in W$ and

$$f(x(q), q) = 0 \qquad (q \in U).$$

Here $x(q)$ is a supplied state for each parameter $q$ (for example a discretized PDE solution), and $G(q) = g(x(q), q)$ is the output. At a point $p \in U$, write $f_x$ and $f_p$ for the $M \times M$ and $M \times P$ [Jacobian matrices](../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) of $y \mapsto f(y, p)$ at $x(p)$ and of $q \mapsto f(x(p), q)$ at $p$, and $g_x$, $g_p$ for the row vectors of partial derivatives of $y \mapsto g(y, p)$ at $x(p)$ and of $q \mapsto g(x(p), q)$ at $p$.

**Theorem.** Suppose that $f_x$ is invertible and that $\lambda \in \mathbb{R}^M$ satisfies the *adjoint equation*

$$f_x^{\mathsf T} \lambda = g_x^{\mathsf T}.$$

Then the row vector of partial derivatives of $G$ at $p$ is

$$\frac{dG}{dp}(p) = g_p - \lambda^{\mathsf T} f_p.$$

For a linear state equation, let moreover $A : \mathbb{R}^P \to \mathbb{R}^{M \times M}$ and $b : \mathbb{R}^P \to \mathbb{R}^M$ be continuously differentiable on $U$ with $f(y, q) = A(q)\,y - b(q)$ for every $(y, q) \in W$. Then the adjoint equation reads $A(p)^{\mathsf T} \lambda = g_x^{\mathsf T}$, and

$$\frac{dG}{dp}(p) = g_p - \lambda^{\mathsf T} \bigl(A_p\, x - b_p\bigr),$$

where $b_p$ is the Jacobian matrix of $b$ at $p$ and $A_p x$ is the $M \times P$ matrix whose $i$-th column is $(\partial A / \partial p_i)(p)\, x(p)$, the derivative of $A$ at $p$ in the $i$-th coordinate direction applied to the fixed state $x(p)$.

## Related topics

- [Implicit function theorem](../real-functions/multivariable-calculus/implicit-function-theorem.md): for $n,m,k\ge1$, if $F$ is a $C^k$ map from an open subset of $\mathbb R^n\times\mathbb R^m$ to $\mathbb R^m$, with $(a,b)$ in its domain, $F(a,b)=0$ and $D_yF(a,b)$ invertible, then near $(a, b)$ the zero set of $F$ is the graph of a unique map $g$ of class $C^k$, with $Dg(x) = -D_yF(x, g(x))^{-1} D_xF(x, g(x))$.

## Sources

- S. G. Johnson, *Notes on adjoint methods for 18.335*, MIT, created 2006, updated April 30, 2021, <https://math.mit.edu/~stevenj/18.336/adjoint.pdf>: §2 (Linear equations), the adjoint equation (1) and the gradient formula for $Ax = b$; §3 (Nonlinear equations), the adjoint equation (2) and the gradient formula (3).
