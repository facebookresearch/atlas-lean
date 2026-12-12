# Hörmander's wavefront set

Let $U \subseteq \mathbb{R}^n$ ($n \ge 1$) be open and $u \in \mathcal{D}'(U)$. Hörmander's wavefront set $\mathrm{WF}(u) \subseteq T^*U \setminus 0$ (where $T^*U \setminus 0 = U \times (\mathbb{R}^n \setminus \{0\})$) refines the singular support by recording both the location $x$ and the covector directions $\xi \neq 0$ lacking rapid Fourier decay.

Use the Fourier convention $\hat{v}(\xi) = \langle v_x, e^{-i x \cdot \xi} \rangle$ for $v \in \mathcal{E}'(\mathbb{R}^n)$ (related to the $2\pi$-normalized Fourier transform by $\xi = 2\pi w$, which leaves conic rapid decay invariant). First, for $v \in \mathcal{E}'(\mathbb{R}^n)$, define its frequency cone $\Sigma(v) \subseteq \mathbb{R}^n \setminus \{0\}$ as the complement of all $\xi_0 \neq 0$ admitting an open conic neighborhood $\Gamma \subseteq \mathbb{R}^n \setminus \{0\}$ (closed under multiplication by $t > 0$) such that for every integer $N \ge 0$ there exists $C_N \ge 0$ with

$$
|\hat{v}(\xi)| \le C_N (1 + |\xi|)^{-N} \qquad \text{for all } \xi \in \Gamma.
$$

For $u \in \mathcal{D}'(U)$ and $x \in U$, define the fiber

$$
\Sigma_x(u) = \bigcap \{\Sigma(\varphi u) : \varphi \in C_c^\infty(U),\ \varphi(x) \neq 0\}.
$$

The wavefront set of $u$ is

$$
\mathrm{WF}(u) = \{(x, \xi) \in U \times (\mathbb{R}^n \setminus \{0\}) : \xi \in \Sigma_x(u)\}.
$$

Equivalently, $(x_0, \xi_0) \notin \mathrm{WF}(u)$ if and only if there exist $\varphi \in C_c^\infty(U)$ with $\varphi(x_0) \neq 0$ and an open conic neighborhood $\Gamma$ of $\xi_0$ on which $\widehat{\varphi u}$ is rapidly decreasing.

## Depends on

- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Definition 8.1.2 and Lemma 8.1.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
