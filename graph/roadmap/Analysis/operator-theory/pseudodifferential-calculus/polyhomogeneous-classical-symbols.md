# Classical (polyhomogeneous) symbols

A symbol $a \in S^m_{1,0}(U \times \mathbb{R}^n)$ ($m \in \mathbb{R}$, $U \subseteq \mathbb{R}^n$ open) is classical (or one-step polyhomogeneous), written $a \in S^m_{\mathrm{cl}}(U \times \mathbb{R}^n)$, if it admits an asymptotic expansion into positively homogeneous terms of degrees $m, m - 1, m - 2, \dots$ for large $|\xi|$.

Precisely, $a \in S^m_{\mathrm{cl}}(U \times \mathbb{R}^n)$ if there exist smooth complex functions $a_{m-j}$ on $U \times (\mathbb{R}^n \setminus \{0\})$ for $j = 0, 1, 2, \dots$, positively homogeneous of degree $m - j$ in $\xi$ (meaning $a_{m-j}(x, t\xi) = t^{m-j} a_{m-j}(x, \xi)$ for all $t > 0$ and $\xi \neq 0$), and an excision function $\chi \in C^\infty(\mathbb{R}^n)$ vanishing near $0$ with $\chi(\xi) = 1$ for $|\xi| \ge 1$, such that for every integer $N \ge 1$,

$$
a(x, \xi) - \chi(\xi) \sum_{j=0}^{N-1} a_{m-j}(x, \xi) \in S^{m - N}_{1,0}(U \times \mathbb{R}^n).
$$

Each homogeneous term $a_{m-j}$ is uniquely determined by $a$ on $U \times (\mathbb{R}^n \setminus \{0\})$ via $a_m(x, \xi) = \lim_{t \to +\infty} t^{-m} a(x, t\xi)$, and $a_m$ is the homogeneous principal symbol of $a$.

## Depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)

## Proof depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](hormander-symbol-classes.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 18.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 1, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
