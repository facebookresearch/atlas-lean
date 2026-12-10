# Calderón–Vaillancourt $L^2$-boundedness theorem

Every global Hörmander symbol $a \in S^0_{\rho,\rho}(\mathbb{R}^n \times \mathbb{R}^n)$ with $0 \le \rho < 1$ (in particular every $a \in S^0_{0,0}(\mathbb{R}^n \times \mathbb{R}^n)$ with all derivatives bounded) quantizes to a bounded operator on $L^2(\mathbb{R}^n)$.

**Theorem.** Let $n \ge 1$ and $0 \le \rho < 1$. There exist an integer $M = M(n, \rho) \ge 0$ and a constant $C = C(n, \rho) > 0$ such that for every $a \in S^0_{\rho,\rho}(\mathbb{R}^n \times \mathbb{R}^n)$ and every $u \in \mathcal{S}(\mathbb{R}^n)$,

$$
\|\operatorname{Op}(a) u\|_{L^2(\mathbb{R}^n)} \le C \left( \sum_{|\alpha|, |\beta| \le M} \sup_{(x, \xi) \in \mathbb{R}^{2n}} \langle \xi \rangle^{\rho(|\beta| - |\alpha|)} |\partial_x^\alpha \partial_\xi^\beta a(x, \xi)| \right) \|u\|_{L^2(\mathbb{R}^n)}.
$$

Consequently $\operatorname{Op}(a)$ (and likewise $\operatorname{Op}^w(a)$) extends uniquely to a bounded linear operator $L^2(\mathbb{R}^n) \to L^2(\mathbb{R}^n)$. The condition $\rho < 1$ is sharp: $L^2$-boundedness fails in general for the forbidden class $S^0_{1,1}(\mathbb{R}^n \times \mathbb{R}^n)$.

## Depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Weyl quantization and equivalence with Kohn–Nirenberg quantization](weyl-quantization-and-symbol-equivalence.md)
- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)

## Proof depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Weyl quantization and equivalence with Kohn–Nirenberg quantization](weyl-quantization-and-symbol-equivalence.md)
- [Cotlar–Stein almost-orthogonality lemma](cotlar-stein-almost-orthogonality-lemma.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)
- [Non-stationary phase estimate](../../distributions/oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md)

## Sources

- Alberto-Pedro Calderón and Rémi Vaillancourt, "A Class of Bounded Pseudo-Differential Operators", *Proc. Natl. Acad. Sci. USA* **69** (1972), 1185–1187, [DOI: 10.1073/pnas.69.5.1185](https://doi.org/10.1073/pnas.69.5.1185).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.6.3, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
