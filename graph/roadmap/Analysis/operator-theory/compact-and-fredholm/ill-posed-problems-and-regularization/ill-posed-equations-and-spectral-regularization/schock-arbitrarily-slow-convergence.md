# Schock's theorem on arbitrarily slow convergence

When a bounded linear operator $T : H_1 \to H_2$ has non-closed range, no linear regularization method achieves a uniform convergence rate over $(\ker T)^\perp$: for any positive decay function $\psi(\delta) \to 0$, there exists an exact solution whose reconstruction error decays slower than $\psi(\delta)$.

**Theorem (Schock, 1985).** Let $T : H_1 \to H_2$ be a bounded linear operator between Hilbert spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ whose range is not closed in $H_2$. Let $(R_\alpha)_{\alpha > 0} \subset \mathcal{B}(H_2, H_1)$ and an a priori choice $\alpha : (0, \infty) \to (0, \infty)$ form a convergent linear regularization method. Then for every function $\psi : (0, \infty) \to (0, \infty)$ satisfying $\lim_{\delta \to 0^+} \psi(\delta) = 0$ (in particular, $\psi(\delta) = \delta^\gamma$ for any $\gamma > 0$), there exists $x^\dagger \in (\ker T)^\perp$ such that

$$
\limsup_{\delta \to 0^+} \frac{1}{\psi(\delta)} \sup_{\|y^\delta - T x^\dagger\| \le \delta} \|R_{\alpha(\delta)} y^\delta - x^\dagger\| = \infty.
$$

**Proof.** Fix any null sequence $\delta_n \downarrow 0$ (for example $\delta_n = 1/n$), and suppose toward a contradiction that the $\limsup$ above is finite for every $x \in (\ker T)^\perp$. Setting $y^\delta = T x$ shows that for each fixed $x \in (\ker T)^\perp$, the sequence of bounded linear operators $B_n : (\ker T)^\perp \to H_1$ defined by

$$
B_n x := \frac{1}{\psi(\delta_n)} \bigl(R_{\alpha(\delta_n)} T x - x\bigr) \qquad (n \ge 1)
$$

is bounded for large $n$ and hence satisfies $\sup_{n \ge 1} \|B_n x\| < \infty$. By the uniform boundedness principle (Banach–Steinhaus theorem) on the Hilbert space $(\ker T)^\perp$, there exists $C < \infty$ with $\|B_n\| \le C$ for all $n \ge 1$, whence $\|R_{\alpha(\delta_n)} T - I_{(\ker T)^\perp}\| \le C \psi(\delta_n) \to 0$. Choosing $n$ with $C \psi(\delta_n) \le 1/2$, every $x \in (\ker T)^\perp$ satisfies

$$
\|x\| \le \|R_{\alpha(\delta_n)} T x\| + \|(R_{\alpha(\delta_n)} T - I) x\| \le \|R_{\alpha(\delta_n)}\|\, \|T x\| + \frac{1}{2}\|x\|,
$$

so $\|T x\| \ge (2 \|R_{\alpha(\delta_n)}\|)^{-1} \|x\|$ (with $R_{\alpha(\delta_n)} \ne 0$ whenever $(\ker T)^\perp \ne \{0\}$). Thus $T^\dagger$ is bounded on $\operatorname{range}(T)$ and hence on $\mathcal{D}(T^\dagger)$, contradicting that $\operatorname{range}(T)$ is not closed.

## Depends on

- [Linear regularization method and parameter choice rule](linear-regularization-method.md)
- [Boundedness of the Moore–Penrose inverse is equivalent to closed range](moore-penrose-bounded-iff-closed-range.md)

## Proof depends on

- [Linear regularization method and parameter choice rule](linear-regularization-method.md)
- [Boundedness of the Moore–Penrose inverse is equivalent to closed range](moore-penrose-bounded-iff-closed-range.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Sources

- E. Schock, [*Approximate solution of ill-posed equations: arbitrarily slow convergence vs. superconvergence*](https://doi.org/10.1007/978-3-0348-9317-6_20), in *Constructive Methods for the Practical Treatment of Integral Equations*, ISNM 73, Birkhäuser, 1985, 234–243.
- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 3.2.
