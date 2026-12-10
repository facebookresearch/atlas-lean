# Sobolev mapping property of pseudodifferential operators

Every global symbol $a \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ with $0 \le \delta < \rho \le 1$ (in particular $S^m_{1,0}$) maps the $L^2$-Sobolev space $H^s(\mathbb{R}^n)$ continuously into $H^{s - m}(\mathbb{R}^n)$ for every real order $s \in \mathbb{R}$.

For $s \in \mathbb{R}$, recall the Bessel-potential norm $\|u\|_{H^s(\mathbb{R}^n)} = \|\Lambda^s u\|_{L^2(\mathbb{R}^n)}$, where $\Lambda^s = \operatorname{Op}(\langle \xi \rangle^s)$ is the Fourier multiplier by $\langle \xi \rangle^s = (1 + |\xi|^2)^{s/2}$.

**Theorem.** Let $m, s \in \mathbb{R}$ and $0 \le \delta < \rho \le 1$. For every $a \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$, the conjugated operator $\Lambda^{s - m} \operatorname{Op}(a) \Lambda^{-s}$ has symbol in $S^0_{\rho,\delta}(\mathbb{R}^{2n})$ (hence in $S^0_{\delta,\delta}(\mathbb{R}^{2n})$), and $\operatorname{Op}(a)$ extends uniquely to a bounded linear operator

$$
\operatorname{Op}(a) \colon H^s(\mathbb{R}^n) \longrightarrow H^{s - m}(\mathbb{R}^n),
$$

with operator norm bounded by a continuous seminorm of $a$ in $S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$. Locally, any properly supported $A \in \Psi^m_{\rho,\delta}(U)$ maps $H^s_{\mathrm{loc}}(U) \to H^{s - m}_{\mathrm{loc}}(U)$ continuously.

## Depends on

- [Kohn–Nirenberg quantization and pseudolocality](kohn-nirenberg-quantization.md)
- [Composition symbol expansion and Poisson bracket commutator](composition-symbol-expansion.md)

## Proof depends on

- [Composition symbol expansion and Poisson bracket commutator](composition-symbol-expansion.md)
- [Calderón–Vaillancourt $L^2$-boundedness theorem](calderon-vaillancourt-l2-boundedness.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 18.1 and Theorem 18.1.13, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 3, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
