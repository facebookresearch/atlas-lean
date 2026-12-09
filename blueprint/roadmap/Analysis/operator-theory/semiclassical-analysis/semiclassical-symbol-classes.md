# Semiclassical symbol classes $S_\delta(m)$ and order functions

Fix dimension $n \ge 1$ and semiclassical parameter $h \in (0, h_0]$ ($h_0 > 0$). An order function $m \colon \mathbb{R}^{2n} \to (0, \infty)$ controls phase-space growth, and the semiclassical symbol class $S_\delta(m)$ ($0 \le \delta \le 1/2$) collects $h$-dependent families $a(x, \xi; h)$ with uniform derivative bounds losing at most $h^{-\delta}$ per derivative.

1. **Order functions.** A measurable function $m \colon \mathbb{R}^{2n} \to (0, \infty)$ is an *order function* if there exist constants $C > 0$ and $N \ge 0$ such that

$$
m(z) \le C \langle z - w \rangle^N m(w) \qquad \text{for all } z, w \in \mathbb{R}^{2n},
$$

where $\langle z \rangle = (1 + |z|^2)^{1/2}$. Standard examples are $m \equiv 1$, $m(x, \xi) = \langle \xi \rangle^k$, and $m(x, \xi) = \langle (x, \xi) \rangle^k$.

2. **Semiclassical symbol classes.** For $0 \le \delta \le 1/2$, a family $a = (a(\cdot; h))_{0 < h \le h_0}$ in $C^\infty(\mathbb{R}^{2n}; \mathbb{C})$ belongs to $S_\delta(m)$ if for every multi-index $\alpha \in \mathbb{N}^{2n}$ there exists $C_\alpha \ge 0$ (independent of $h$) such that

$$
|\partial_z^\alpha a(z; h)| \le C_\alpha h^{-\delta |\alpha|} m(z) \qquad \text{for all } z \in \mathbb{R}^{2n},\ h \in (0, h_0].
$$

We write $S(m) = S_0(m)$. The Kohn–Nirenberg semiclassical symbol class $S^k_h(\mathbb{R}^{2n})$ (and $S^k_h(T^*M)$ on a compact smooth manifold $M$, via coordinate charts) consists of $h$-dependent symbols obeying the fiber-decay bounds

$$
|\partial_x^\alpha \partial_\xi^\beta a(x, \xi; h)| \le C_{\alpha,\beta} \langle \xi \rangle^{k - |\beta|}
$$

uniformly in $h \in (0, h_0]$.

## Depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](../pseudodifferential-calculus/hormander-symbol-classes.md)

## Proof depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](../pseudodifferential-calculus/hormander-symbol-classes.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Section 4.4 and Section 14.2, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
