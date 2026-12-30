# Gamma-half-convexity criterion for cyclic ODEs

This page takes the $\gamma^{1/2}$-convexity condition from two-gene switches to cyclic chains of $n$ genes. In such a chain, each gene is regulated by the previous one and the first gene by the last one. The page asks how many equilibria and stable equilibria such a cyclic ODE can have.

**System.** For $n \ge 2$ consider the cyclic $n$-dimensional ODE on $\mathbb{R}_+^n$, where $\mathbb{R}_+ = [0, \infty)$, $x_1, \dots, x_n$ are the state variables, and a dot is the time derivative:

$$
\dot x_1 = f_1(x_n) - x_1, \qquad \dot x_i = f_i(x_{i-1}) - x_i \quad (2 \le i \le n).
$$

Here $f_1,\dots,f_n \in C^3(\mathbb R_+,\mathbb R_+)$, the three times continuously differentiable maps from $\mathbb R_+$ to $\mathbb R_+$. They are monotone, with $|f_i'| > 0$ on $\mathbb R_+$, and an even number of them is decreasing. Write $F = f_n \circ \dots \circ f_1$ for the composite that applies $f_1$ first and $f_n$ last. The equilibria of the system are in bijection with the fixed points of $F$. The system is at most bistable if it has at most two stable equilibria.

**$\gamma^{1/2}$-convexity.** A strictly monotone $f \in C^3(\mathbb R_+)$ is *$\gamma^{1/2}$-convex* if $\gamma_f^{1/2} = 1/\sqrt{|f'|}$ is convex on $\mathbb R_+$. Equivalently, $f' f''' \le \tfrac{3}{2} (f'')^2$. The function $f$ is *$\gamma^{1/2}$-concave* if $1/\sqrt{|f'|}$ is concave. The strict versions use strict convexity or concavity.

**Proposition.** For the cyclic system above, assume in the concave case that $F(0) > 0$. Then, if all $f_i$ are $\gamma^{1/2}$-convex (resp. $\gamma^{1/2}$-concave) and at least one is strictly so, the system has at most three (resp. at most one) equilibria; if moreover $(f_n \circ \dots \circ f_1)'(x) \ne 1$ at every fixed point $x$ of $f_n \circ \dots \circ f_1$, the system is at most bistable.

The source states the concave case without the hypothesis $F(0) > 0$, but the bound fails without it. For example, with $n = 2$, $f_1(x) = x$ and $f_2(x) = 6\big(1 - (1+x)^{-1/2}\big)$, both points $(0,0)$ and $(3,3)$ are equilibria. The hypothesis holds when every $f_i$ takes only positive values.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Guilberteau, C. Pouchol, N. Pouradier Duteil, "Monostability and bistability of biological switches", arXiv:2104.04227 (2021): Section 3.2 (definition of $\gamma^{1/2}$-convex functions), Section 3.3, subsection "An extension to cyclic $n$-dimensional ODEs", Proposition 8. <https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology 83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>.
