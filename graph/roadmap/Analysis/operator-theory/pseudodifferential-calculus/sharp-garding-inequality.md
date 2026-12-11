# Sharp Gårding inequality

If a global scalar symbol $a \in S^m_{1,0}(\mathbb{R}^n \times \mathbb{R}^n)$ has nonnegative real part $\operatorname{Re} a(x, \xi) \ge 0$ everywhere, then $\operatorname{Op}(a)$ is bounded below up to a one-order-lower Sobolev error.

Take the $L^2(\mathbb{R}^n)$ inner product $\langle u, v \rangle_{L^2} = \int u \bar{v}\,dx$.

**Theorem (Hörmander).** Let $a \in S^m_{1,0}(\mathbb{R}^{2n}; \mathbb{C})$ satisfy $\operatorname{Re} a(x, \xi) \ge 0$ for all $(x, \xi) \in \mathbb{R}^{2n}$. Then there exists a constant $C > 0$, depending continuously on finitely many $S^m_{1,0}$ seminorms of $a$, such that

$$
\operatorname{Re} \langle \operatorname{Op}(a) u, u \rangle_{L^2} \ge -C \|u\|_{H^{(m - 1)/2}(\mathbb{R}^n)}^2 \qquad \text{for all } u \in \mathcal{S}(\mathbb{R}^n).
$$

More generally, for $a \in S^m_{\rho,\delta}$ with $0 \le \delta < \rho \le 1$, the lower bound holds with the Sobolev norm $H^{(m - (\rho - \delta))/2}$. In particular, for $m = 1$ in $S^1_{1,0}$,

$$
\operatorname{Re} \langle \operatorname{Op}(a) u, u \rangle_{L^2} \ge -C \|u\|_{L^2}^2.
$$

## Depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Sobolev mapping property of pseudodifferential operators](sobolev-boundedness-of-pseudodifferential-operators.md)

## Proof depends on

- [Weyl quantization and equivalence with Kohn–Nirenberg quantization](weyl-quantization-and-symbol-equivalence.md)
- [Composition symbol expansion and Poisson bracket commutator](composition-symbol-expansion.md)
- [Calderón–Vaillancourt $L^2$-boundedness theorem](calderon-vaillancourt-l2-boundedness.md)
- [Sobolev mapping property of pseudodifferential operators](sobolev-boundedness-of-pseudodifferential-operators.md)

## Sources

- Lars Hörmander, "Pseudo-differential Operators and Non-elliptic Boundary Problems", *Annals of Mathematics* **83** (1966), 129–209, [DOI: 10.2307/1970473](https://doi.org/10.2307/1970473).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.1.14, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
