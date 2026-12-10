# Non-stationary phase estimate

Let $U \subseteq \mathbb{R}^n$ ($n \ge 1$) be open, let $\varphi \in C^\infty(U; \mathbb{R})$ be real-valued, and let $u \in C_c^\infty(U; \mathbb{C})$ satisfy $\nabla \varphi(x) \neq 0$ for all $x \in \operatorname{supp}(u)$. Then the oscillatory integral $I(\lambda) = \int_U e^{i \lambda \varphi(x)} u(x)\,dx$ decays faster than every negative power of $\lambda$ as $\lambda \to +\infty$.

Precisely, let $K = \operatorname{supp}(u) \subset U$. Since $K$ is compact and $|\nabla \varphi|$ is continuous and strictly positive on $K$, there exists $\delta > 0$ such that $|\nabla \varphi(x)| \ge \delta$ for all $x \in K$. On an open neighborhood of $K$ where $|\nabla \varphi| > 0$, define the first-order differential operator

$$
L = \frac{1}{i |\nabla \varphi(x)|^2} \sum_{j=1}^n \frac{\partial \varphi}{\partial x_j}(x) \frac{\partial}{\partial x_j},
$$

which satisfies $L(e^{i \lambda \varphi}) = \lambda e^{i \lambda \varphi}$. Integrating by parts $N$ times with the formal transpose ${}^t L$ yields, for every integer $N \ge 0$ and every $\lambda > 0$,

$$
\left| \int_U e^{i \lambda \varphi(x)} u(x)\,dx \right| = \lambda^{-N} \left| \int_U e^{i \lambda \varphi(x)} ({}^t L)^N u(x)\,dx \right| \le C_N \lambda^{-N} \sum_{|\alpha| \le N} \sup_{x \in K} |\partial^\alpha u(x)|,
$$

where the constant $C_N$ depends only on $n$, $N$, the volume of $K$, $\delta^{-1}$, and upper bounds on $|\partial^\beta \varphi|$ on $K$ for $1 \le |\beta| \le N + 1$.

## Depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Proof depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 7.7.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Proposition 2.1, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
