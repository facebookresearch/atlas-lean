# Composition symbol expansion and Poisson bracket commutator

Let $0 \le \delta < \rho \le 1$, $a \in S^{m_1}_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$, and $b \in S^{m_2}_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$. Then $\operatorname{Op}(a)\operatorname{Op}(b) = \operatorname{Op}(a \# b)$ for a unique symbol $a \# b$ in $S^{m_1 + m_2}_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ admitting the Kohn–Nirenberg asymptotic product expansion.

Write $D_x^\alpha = (-i)^{|\alpha|} \partial_x^\alpha$.

**Theorem.** Under the hypotheses above (or locally for properly supported operators in $\Psi^{m_1}_{\rho,\delta}(U)$ and $\Psi^{m_2}_{\rho,\delta}(U)$), the composition is $\operatorname{Op}(a)\operatorname{Op}(b) = \operatorname{Op}(a \# b)$ with $a \# b \in S^{m_1 + m_2}_{\rho,\delta}$ satisfying the asymptotic expansion

$$
(a \# b)(x, \xi) \sim \sum_{\alpha \in \mathbb{N}^n} \frac{1}{\alpha!} (\partial_\xi^\alpha a)(x, \xi) (D_x^\alpha b)(x, \xi),
$$

and the bilinear map $(a, b) \mapsto a \# b$ is continuous in the Fréchet symbol topologies.

**Commutator corollary.** The commutator $[\operatorname{Op}(a), \operatorname{Op}(b)]$ belongs to $\Psi^{m_1 + m_2 - (\rho - \delta)}_{\rho,\delta}$, and its symbol satisfies

$$
(a \# b - b \# a)(x, \xi) - \frac{1}{i} \{a, b\}(x, \xi) \in S^{m_1 + m_2 - 2(\rho - \delta)}_{\rho,\delta},
$$

where the canonical Poisson bracket on $T^*\mathbb{R}^n$ is

$$
\{a, b\} = \sum_{j=1}^n (\partial_{\xi_j} a \, \partial_{x_j} b - \partial_{x_j} a \, \partial_{\xi_j} b).
$$

## Depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Asymptotic Borel summation of symbols](asymptotic-borel-summation-of-symbols.md)
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md)

## Proof depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Asymptotic Borel summation of symbols](asymptotic-borel-summation-of-symbols.md)
- [Stationary phase asymptotic expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)
- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/poisson-bracket.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.1.8 and Theorem 18.5.4, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 3, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
