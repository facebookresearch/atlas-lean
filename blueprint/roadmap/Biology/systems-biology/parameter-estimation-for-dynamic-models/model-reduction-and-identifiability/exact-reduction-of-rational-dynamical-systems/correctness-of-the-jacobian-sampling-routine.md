# Correctness of the Jacobian sampling routine

This page concerns the routine that picks random integer points at which to evaluate the Jacobian of an ODE system with rational right-hand side, as used by the randomised lumping algorithm. It asks how likely the evaluated Jacobians are to span the whole space of the Jacobian's values.

**Setting.** Consider $\dot{\mathbf x} = \mathbf f(\mathbf x)$ with $\mathbf x = (x_1,\dots,x_n)^T$ and $\mathbf f = (f_1,\dots,f_n)^T \in \mathbb{R}(\mathbf x)^n$. Here $\mathbb{R}(\mathbf x)$ is the set of rational functions in $\mathbf x$ with real coefficients. Write each $f_i$ as a quotient of coprime polynomials, its numerator and its denominator. Let $J(\mathbf x) = (\partial f_i/\partial x_j)_{i,j}$ be the Jacobian matrix of $\mathbf f$. It is well-defined at every point where no denominator of $\mathbf f$ vanishes. Write $J(\mathbf x) = \sum_k J_k\,m_k(\mathbf x)$ with constant matrices $J_k \in \mathbb{R}^{n \times n}$ and linearly independent rational functions $m_k$. The span of the $J_k$ is the space spanned by the values of $J$ at the points where $J$ is well-defined, and its dimension $d$ is at most $n^2$. For matrices $A_1,\dots,A_r$, $\mathrm{span}\{A_1,\dots,A_r\}$ is the real vector space they span (the zero space when $r = 0$). Let $D_d$ be the maximum degree of the denominators of the entries of $\mathbf f$, and let $D_n$ be the maximum degree of their numerators. Let $\varepsilon \in (0,1)$ be prescribed.

The **sampling routine** starts with $s = 0$ and repeats these steps:

1. It draws $\mathbf x_{s+1}$ with each coordinate an integer sampled uniformly at random from $\{1,2,\dots,N\}$, where $N = \lfloor n^2(D_n + (2s+1)D_d)/\varepsilon + n D_d \rfloor + 1$. It redraws the point until no denominator of $\mathbf f$ vanishes at $\mathbf x_{s+1}$.
2. It computes $J(\mathbf x_{s+1})$.
3. If $J(\mathbf x_{s+1}) \in \mathrm{span}\{J(\mathbf x_1),\dots,J(\mathbf x_s)\}$, it returns $\mathbf x_1,\dots,\mathbf x_s$. Otherwise it increases $s$ by one.

"With probability" means that, for a fixed input, the probability is taken over the random choices the routine makes.

**Proposition.** For a prescribed $\varepsilon \in (0,1)$, the sampling routine produces with probability at least $1 - \varepsilon$ enough points for the spaces spanned by the evaluated Jacobians and by the $J_k$ to coincide. That is, the returned points satisfy $\mathrm{span}\{J(\mathbf x_1),\dots,J(\mathbf x_s)\} = \mathrm{span}\{J_k\}_k$.

## Proof sketch

Each step that does not return adds a value of $J$ outside the current span, so the span grows by one dimension. So the routine returns after at most $d + 1$ draws, and at most $d$ of its tests are made while the current span is still a proper subspace of $\mathrm{span}\{J_k\}_k$. The routine can return a wrong answer only at one of these tests. At such a test, the source's per-step bound (Proposition prop:sampling, a consequence of the Schwartz–Zippel lemma) applies with $\varepsilon/n^2$ in place of $\varepsilon$, because $N > n^2(D_n + (2s+1)D_d)/\varepsilon + nD_d$. It says that a fresh point at which $J$ is well-defined falls into the current span with probability less than $\varepsilon/n^2$. A union bound over at most $d \le n^2$ such tests gives a total failure probability less than $\varepsilon$.

The source states the routine with $\varepsilon$ in place of $\varepsilon/n^2$ in the formula for $N$ and claims the same bound. With that choice the per-step bound does not control the whole routine. For example, take $n = 4$, $\mathbf f = (x_1, x_1^2, x_1^3, x_1^4)$ and $\varepsilon = 1/10$. Then $N = 41$, and the routine succeeds only when its first four values of $x_1$ are distinct, which has probability $40\cdot 39\cdot 38/41^3 < 9/10$.

## Sources

- Antonio Jiménez-Pastor, Joshua Paul Jacob and Gleb Pogudin, "Exact Linear Reduction for Rational Dynamical Systems", in *Lecture Notes in Computer Science*, Springer International Publishing, 2022, 198–216, <https://doi.org/10.1007/978-3-031-15034-0_10>. Preprint version: arXiv:2201.13373 (2022), Section 3.3, the Proposition after Algorithm 4 (correctness of Algorithm 4), resting on Proposition (prop:sampling), proved in the Appendix, <https://doi.org/10.48550/arXiv.2201.13373>.
