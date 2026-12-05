# Paley–Wiener–Schwartz theorem

Fix $n \ge 1$, a radius $R > 0$, and the Fourier–Laplace convention $\hat{u}(\zeta) = \langle u_x, e^{-i x \cdot \zeta} \rangle$ (related to the $2\pi$-normalized transform by $\zeta = 2\pi w$). The Paley–Wiener–Schwartz theorem characterizes $\mathcal{E}'(\mathbb{R}^n)$ and $C_c^\infty(\mathbb{R}^n)$ by exponential-type bounds on $\hat{u}$.

Let $B_R = \{x \in \mathbb{R}^n : |x| \le R\}$ denote the closed Euclidean ball of radius $R$.

1. **Smooth case.** An entire holomorphic function $U \colon \mathbb{C}^n \to \mathbb{C}$ is the Fourier–Laplace transform of a function $u \in C_c^\infty(\mathbb{R}^n)$ with $\operatorname{supp}(u) \subseteq B_R$ if and only if for every integer $N \ge 0$ there exists a constant $C_N \ge 0$ such that

$$
|U(\zeta)| \le C_N (1 + |\zeta|)^{-N} e^{R |\operatorname{Im} \zeta|} \qquad \text{for all } \zeta \in \mathbb{C}^n.
$$

2. **Distributional case.** An entire holomorphic function $U \colon \mathbb{C}^n \to \mathbb{C}$ is the Fourier–Laplace transform of a distribution $u \in \mathcal{E}'(\mathbb{R}^n)$ with $\operatorname{supp}(u) \subseteq B_R$ if and only if there exist an integer $M \ge 0$ and a constant $C \ge 0$ such that

$$
|U(\zeta)| \le C (1 + |\zeta|)^{M} e^{R |\operatorname{Im} \zeta|} \qquad \text{for all } \zeta \in \mathbb{C}^n.
$$

In the distributional direction, if $u \in \mathcal{E}'(\mathbb{R}^n)$ has order $N$ and support in $B_R$, then the estimate holds with $M = N$; conversely, the estimate with exponent $M$ implies $u \in \mathcal{E}'(\mathbb{R}^n)$ is supported in $B_R$ (with order at most $M + n + 1$).

## Depends on

- [Compactly supported distributions and finite order](compactly-supported-distributions.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Compactly supported distributions and finite order](compactly-supported-distributions.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 7.3.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
