# Characteristic set and elliptic pseudodifferential symbols

Let $U \subseteq \mathbb{R}^n$ be open and $a \in S^m_{\rho,\delta}(U \times \mathbb{R}^n)$ ($0 \le \delta < \rho \le 1$). A covector $(x_0, \xi_0) \in T^*U \setminus 0$ is elliptic (non-characteristic) for $A = \operatorname{Op}(a)$ if $|a(x, \xi)|$ is bounded below by $c \langle \xi \rangle^m$ on a conic neighborhood of $(x_0, \xi_0)$ for large $|\xi|$.

Precisely, $(x_0, \xi_0) \in U \times (\mathbb{R}^n \setminus \{0\})$ lies in the elliptic set $\operatorname{Ell}_m(A)$ if there exist an open neighborhood $V \subseteq U$ of $x_0$, an open conic neighborhood $\Gamma \subseteq \mathbb{R}^n \setminus \{0\}$ of $\xi_0$, and constants $c > 0$, $R > 0$ such that

$$
|a(x, \xi)| \ge c \langle \xi \rangle^m \qquad \text{for all } x \in V,\ \xi \in \Gamma,\ |\xi| \ge R
$$

(for an $N \times N$ square system, $a(x, \xi)$ is invertible with $\|a(x, \xi)^{-1}\| \le c^{-1} \langle \xi \rangle^{-m}$ on that region). The characteristic set is the closed conic complement

$$
\operatorname{Char}_m(A) = (T^*U \setminus 0) \setminus \operatorname{Ell}_m(A).
$$

The symbol $a$ (and operator $A$) is elliptic on $U$ if $\operatorname{Char}_m(A) = \emptyset$. For a classical symbol $a \in S^m_{\mathrm{cl}}(U \times \mathbb{R}^n)$ with homogeneous principal symbol $a_m$, the characteristic set is

$$
\operatorname{Char}_m(A) = \{(x, \xi) \in T^*U \setminus 0 : \det a_m(x, \xi) = 0\}.
$$

## Depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](../pseudodifferential-calculus/hormander-symbol-classes.md)
- [Classical (polyhomogeneous) symbols](../pseudodifferential-calculus/polyhomogeneous-classical-symbols.md)
- [Kohn–Nirenberg quantization and pseudolocality](../pseudodifferential-calculus/kohn-nirenberg-quantization.md)

## Proof depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](../pseudodifferential-calculus/hormander-symbol-classes.md)
- [Classical (polyhomogeneous) symbols](../pseudodifferential-calculus/polyhomogeneous-classical-symbols.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 18.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
