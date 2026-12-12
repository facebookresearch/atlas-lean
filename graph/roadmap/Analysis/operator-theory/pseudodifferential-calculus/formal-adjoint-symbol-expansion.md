# Formal-adjoint symbol expansion for pseudodifferential operators

For any symbol $a \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ with $0 \le \delta < \rho \le 1$, the formal $L^2$-adjoint of the Kohn–Nirenberg operator $\operatorname{Op}(a)$ is again a Kohn–Nirenberg pseudodifferential operator $\operatorname{Op}(a^*)$ of the same class, with an explicit asymptotic expansion for $a^*$.

Equip $L^2(\mathbb{R}^n)$ with the inner product $\langle u, v \rangle_{L^2} = \int u \bar{v}\,dx$, and write $D_x^\alpha = (-i)^{|\alpha|} \partial_x^\alpha$.

**Theorem.** Let $0 \le \delta < \rho \le 1$ and $a \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$. Then there exists a unique symbol $a^* \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ such that

$$
\langle \operatorname{Op}(a) u, v \rangle_{L^2} = \langle u, \operatorname{Op}(a^*) v \rangle_{L^2} \qquad \text{for all } u, v \in \mathcal{S}(\mathbb{R}^n),
$$

given by $a^* = e^{i\langle D_x, D_\xi \rangle} \bar{a}$ and admitting the asymptotic expansion in $S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$

$$
a^*(x, \xi) \sim \sum_{\alpha \in \mathbb{N}^n} \frac{1}{\alpha!} \partial_\xi^\alpha D_x^\alpha \overline{a(x, \xi)}.
$$

In particular, $a^* - \bar{a}$ lies in $S^{m - (\rho - \delta)}_{\rho,\delta}(\mathbb{R}^{2n})$, and the same asymptotic expansion holds locally for properly supported operators in $\Psi^m_{\rho,\delta}(U)$ modulo $S^{-\infty}(U \times \mathbb{R}^n)$.

## Depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Asymptotic Borel summation of symbols](asymptotic-borel-summation-of-symbols.md)

## Proof depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Asymptotic Borel summation of symbols](asymptotic-borel-summation-of-symbols.md)
- [Stationary phase asymptotic expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.1.7, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 3, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
