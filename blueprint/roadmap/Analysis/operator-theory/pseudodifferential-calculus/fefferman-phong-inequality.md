# Fefferman–Phong inequality

For a nonnegative real-valued scalar symbol $a \in S^2_{1,0}(\mathbb{R}^n \times \mathbb{R}^n)$, the Fefferman–Phong inequality improves the sharp Gårding lower bound by a full additional derivative, controlling $\langle \operatorname{Op}^w(a) u, u \rangle_{L^2}$ from below by $-C \|u\|_{L^2}^2$.

**Theorem (Fefferman–Phong).** Let $a \in S^2_{1,0}(\mathbb{R}^n \times \mathbb{R}^n; \mathbb{R})$ be a real-valued scalar symbol satisfying $a(x, \xi) \ge 0$ for all $(x, \xi) \in \mathbb{R}^n \times \mathbb{R}^n$. Then there exists a constant $C > 0$, depending continuously on finitely many $S^2_{1,0}$ seminorms of $a$, such that

$$
\langle \operatorname{Op}^w(a) u, u \rangle_{L^2(\mathbb{R}^n)} \ge -C \|u\|_{L^2(\mathbb{R}^n)}^2 \qquad \text{for all } u \in \mathcal{S}(\mathbb{R}^n).
$$

Equivalently, for any nonnegative real scalar symbol $a \in S^m_{1,0}(\mathbb{R}^{2n})$,

$$
\langle \operatorname{Op}^w(a) u, u \rangle_{L^2} \ge -C \|u\|_{H^{(m-2)/2}}^2.
$$

Because $\operatorname{Op}(a) - \operatorname{Op}^w(a)$ has a purely imaginary order-$1$ part for real $a \in S^2_{1,0}$, the same lower bound also holds for $\operatorname{Re} \langle \operatorname{Op}(a) u, u \rangle_{L^2}$ in Kohn–Nirenberg quantization.

## Depends on

- [Weyl quantization and equivalence with Kohn–Nirenberg quantization](weyl-quantization-and-symbol-equivalence.md)
- [Sobolev mapping property of pseudodifferential operators](sobolev-boundedness-of-pseudodifferential-operators.md)
- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)

## Proof depends on

- [Weyl quantization and equivalence with Kohn–Nirenberg quantization](weyl-quantization-and-symbol-equivalence.md)
- [Sharp Gårding inequality](sharp-garding-inequality.md)
- [Calderón–Vaillancourt $L^2$-boundedness theorem](calderon-vaillancourt-l2-boundedness.md)
- [Composition symbol expansion and Poisson bracket commutator](composition-symbol-expansion.md)

## Sources

- Charles Fefferman and Duong H. Phong, "On positivity of pseudo-differential operators", *Proc. Natl. Acad. Sci. USA* **75** (1978), 4673–4674, [DOI: 10.1073/pnas.75.10.4673](https://doi.org/10.1073/pnas.75.10.4673).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.6.8, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
