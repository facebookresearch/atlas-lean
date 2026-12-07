# Elliptic Sobolev regularity and a priori estimates

If $P \in \Psi^m_{1,0}(U)$ is a properly supported elliptic pseudodifferential operator on an open set $U \subseteq \mathbb{R}^n$ and $u \in \mathcal{D}'(U)$ satisfies $Pu \in H^s_{\mathrm{loc}}(U)$, then $u$ gains $m$ full derivatives in $L^2$-Sobolev regularity: $u \in H^{s + m}_{\mathrm{loc}}(U)$, with a quantitative local estimate when $P$ is a differential operator.

**Theorem.** Let $P \in \Psi^m_{1,0}(U)$ be properly supported and elliptic, and let $s, t \in \mathbb{R}$.

1. If $u \in \mathcal{D}'(U)$ satisfies $Pu \in H^s_{\mathrm{loc}}(U)$, then $u \in H^{s + m}_{\mathrm{loc}}(U)$.
2. If moreover $P$ is a differential operator (so that it is local), then for any cutoffs $\chi_1, \chi_2 \in C_c^\infty(U)$ with $\chi_2 \equiv 1$ on an open neighborhood of $\operatorname{supp}(\chi_1)$, there exists a constant $C > 0$ such that

    $$
    \|\chi_1 u\|_{H^{s + m}(\mathbb{R}^n)} \le C \left( \|\chi_2 P u\|_{H^s(\mathbb{R}^n)} + \|\chi_2 u\|_{H^t(\mathbb{R}^n)} \right)
    $$

    for every $u \in \mathcal{D}'(U)$ with $\chi_2 P u \in H^s(\mathbb{R}^n)$ and $\chi_2 u \in H^t(\mathbb{R}^n)$. (The pseudolocal estimate for a general $\Psi\mathrm{DO}$ needs a second cutoff depending on the kernel supports of $P$ and its parametrix, or a fixed compact support for $u$.)

## Depends on

- [Characteristic set and elliptic pseudodifferential symbols](characteristic-set-and-elliptic-symbols.md)
- [Sobolev mapping property of pseudodifferential operators](../pseudodifferential-calculus/sobolev-boundedness-of-pseudodifferential-operators.md)

## Proof depends on

- [Elliptic parametrix construction](elliptic-parametrix-construction.md)
- [Sobolev mapping property of pseudodifferential operators](../pseudodifferential-calculus/sobolev-boundedness-of-pseudodifferential-operators.md)
- [Composition symbol expansion and Poisson bracket commutator](../pseudodifferential-calculus/composition-symbol-expansion.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 18.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
