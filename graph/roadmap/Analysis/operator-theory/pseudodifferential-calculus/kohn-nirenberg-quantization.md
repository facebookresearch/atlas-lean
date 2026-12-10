# Kohn–Nirenberg quantization and pseudolocality

For a symbol $a \in S^m_{\rho,\delta}(U \times \mathbb{R}^n)$ ($U \subseteq \mathbb{R}^n$ open, $0 \le \delta < 1$, $0 < \rho \le 1$), the Kohn–Nirenberg (left) quantization $\operatorname{Op}(a) = a(x, D)$ acts on $u \in C_c^\infty(U)$ by the oscillatory Fourier integral with phase $(x - y) \cdot \xi$.

Under the Fourier convention $\hat{u}(\xi) = \int_{\mathbb{R}^n} e^{-iy\cdot\xi} u(y)\,dy$ (related to the $2\pi$-normalized transform by $\xi = 2\pi w$), define

$$
(\operatorname{Op}(a) u)(x) = (2\pi)^{-n} \int_{\mathbb{R}^n} e^{i x \cdot \xi} a(x, \xi) \hat{u}(\xi)\,d\xi = (2\pi)^{-n} \iint_{U \times \mathbb{R}^n} e^{i(x-y)\cdot\xi} a(x, \xi) u(y)\,dy\,d\xi.
$$

For $a \in S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ with $\delta < 1$, $\operatorname{Op}(a)$ maps $\mathcal{S}(\mathbb{R}^n) \to \mathcal{S}(\mathbb{R}^n)$ continuously and extends by duality to $\mathcal{S}'(\mathbb{R}^n) \to \mathcal{S}'(\mathbb{R}^n)$. On an open set $U \subseteq \mathbb{R}^n$, the space $\Psi^m_{\rho,\delta}(U)$ consists of operators $A = \operatorname{Op}(a) + R$ with $a \in S^m_{\rho,\delta}(U \times \mathbb{R}^n)$ and smoothing kernel $K_R \in C^\infty(U \times U)$. Every $A \in \Psi^m_{\rho,\delta}(U)$ has Schwartz kernel smooth off the diagonal $\{x = y\}$ with $\mathrm{WF}'(K_A) \subseteq \Delta(T^*U \setminus 0)$, and hence is microlocally pseudolocal:

$$
\mathrm{WF}(Au) \subseteq \mathrm{WF}(u)
$$

for every $u \in \mathcal{E}'(U)$. When $A \in \Psi^m_{\rho,\delta}(U)$ is properly supported, both $A$ and its formal transpose map $C_c^\infty(U) \to C_c^\infty(U)$ continuously, so $A$ extends continuously to $\mathcal{D}'(U) \to \mathcal{D}'(U)$ and obeys $\mathrm{WF}(Au) \subseteq \mathrm{WF}(u)$ for all $u \in \mathcal{D}'(U)$.

## Depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)
- [Phase functions and oscillatory integrals](../../distributions/oscillatory-integrals-and-kernels/phase-function-and-oscillatory-integral.md)
- [Schwartz kernel theorem](../../distributions/oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md)
- [Hörmander's wavefront set](../../distributions/wavefront-sets/hormander-wavefront-set.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)
- [Regularization and singular support of oscillatory integrals](../../distributions/oscillatory-integrals-and-kernels/oscillatory-integral-regularization-and-sing-supp.md)
- [Wavefront set of an oscillatory integral](../../distributions/wavefront-sets/wavefront-set-of-oscillatory-integrals.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 18.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 3, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
