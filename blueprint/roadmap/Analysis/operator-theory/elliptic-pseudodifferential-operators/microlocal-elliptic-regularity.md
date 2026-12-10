# Microlocal elliptic regularity

For every properly supported pseudodifferential operator $P \in \Psi^m_{\rho,\delta}(U)$ ($0 \le \delta < \rho \le 1$) and every distribution $u \in \mathcal{D}'(U)$, singularities of $u$ that do not appear in $Pu$ must lie inside the characteristic set $\operatorname{Char}_m(P)$.

**Theorem (Microlocal elliptic regularity).** Under the hypotheses above,

$$
\mathrm{WF}(Pu) \subseteq \mathrm{WF}(u) \subseteq \mathrm{WF}(Pu) \cup \operatorname{Char}_m(P).
$$

In particular:

1. If $P$ is elliptic on $U$ ($\operatorname{Char}_m(P) = \emptyset$), then $\mathrm{WF}(u) = \mathrm{WF}(Pu)$ and hence $\operatorname{sing\,supp}(u) = \operatorname{sing\,supp}(Pu)$ (every elliptic pseudodifferential operator is hypoelliptic).
2. Every distributional solution of a homogeneous elliptic equation $Pu = 0$ (or more generally $Pu \in C^\infty(U)$) is automatically smooth: $u \in C^\infty(U)$.

## Depends on

- [Characteristic set and elliptic pseudodifferential symbols](characteristic-set-and-elliptic-symbols.md)
- [Hörmander's wavefront set](../../distributions/wavefront-sets/hormander-wavefront-set.md)
- [Kohn–Nirenberg quantization and pseudolocality](../pseudodifferential-calculus/kohn-nirenberg-quantization.md)

## Proof depends on

- [Kohn–Nirenberg quantization and pseudolocality](../pseudodifferential-calculus/kohn-nirenberg-quantization.md)
- [Elliptic parametrix construction](elliptic-parametrix-construction.md)
- [Projection, conic closedness, and microlocal localization of wavefront sets](../../distributions/wavefront-sets/wavefront-set-projection-and-localization.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 8.3.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Theorem 18.1.28, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 7, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
