# Weyl quantization and equivalence with Kohn–Nirenberg quantization

For a symbol $a \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ ($0 \le \delta \le \rho \le 1$, $\delta < 1$), the Weyl quantization $\operatorname{Op}^w(a)$ evaluates $a$ at the midpoint $\tfrac{1}{2}(x + y)$, makes real symbols formally self-adjoint, and agrees with Kohn–Nirenberg quantization via an explicit exponential-differential transition map.

Define $\operatorname{Op}^w(a)$ on $\mathcal{S}(\mathbb{R}^n)$ by the oscillatory integral

$$
(\operatorname{Op}^w(a) u)(x) = (2\pi)^{-n} \iint_{\mathbb{R}^{2n}} e^{i(x - y) \cdot \xi} a\!\left(\frac{x + y}{2}, \xi\right) u(y)\,dy\,d\xi.
$$

With respect to the $L^2(\mathbb{R}^n)$ inner product $\langle u, v \rangle_{L^2} = \int u \bar{v}\,dx$, the formal adjoint satisfies $(\operatorname{Op}^w(a))^* = \operatorname{Op}^w(\bar{a})$; in particular, $\operatorname{Op}^w(a)$ is formally self-adjoint on $\mathcal{S}(\mathbb{R}^n)$ if and only if $a$ is real-valued.

**Theorem (Quantization equivalence).** Assume $0 \le \delta < \rho \le 1$. For every $a \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ there is a unique $b \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ such that $\operatorname{Op}^w(a) = \operatorname{Op}(b)$, given by $b = e^{\frac{i}{2}\langle D_x, D_\xi \rangle} a$ (where $D = -i\partial$) with asymptotic expansion

$$
b(x, \xi) \sim \sum_{\alpha \in \mathbb{N}^n} \frac{1}{\alpha!} \left(-\frac{i}{2}\right)^{|\alpha|} \partial_x^\alpha \partial_\xi^\alpha a(x, \xi)
$$

in $S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$, and conversely $a = e^{-\frac{i}{2}\langle D_x, D_\xi \rangle} b$.

## Depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)
- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)

## Proof depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Asymptotic Borel summation of symbols](asymptotic-borel-summation-of-symbols.md)
- [Stationary phase asymptotic expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 18.5 and Theorem 18.5.10, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
