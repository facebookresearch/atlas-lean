# Periodic Schrödinger Strichartz estimate on the torus

On the $d$-dimensional torus $\mathbb{T}^d$, frequency-localized solutions of the linear Schrödinger equation satisfy the sharp scale-invariant Strichartz inequality with arbitrarily small $N^\varepsilon$ derivative loss for $p \ge 2(d+2)/d$.

Let $d \ge 1$ and $N \ge 1$ be integers, and let $u_0 \in L^2(\mathbb{T}^d)$ be a trigonometric polynomial on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ whose Fourier coefficients $\widehat{u_0}(k)$ vanish whenever $|k| > N$. Write

$$(e^{it\Delta} u_0)(x) = \sum_{\substack{k \in \mathbb{Z}^d \\ |k| \le N}} \widehat{u_0}(k) e^{2\pi i (k \cdot x - 2\pi |k|^2 t)}.$$

Then for every $p \ge \frac{2(d+2)}{d}$ and every $\varepsilon > 0$, there exists a constant $C_{\varepsilon, d, p} > 0$ independent of $N$ and $u_0$ such that

$$\|e^{it\Delta} u_0\|_{L^p(\mathbb{T}^d \times [0, 1])} \le C_{\varepsilon, d, p} N^{\frac{d}{2} - \frac{d+2}{p} + \varepsilon} \|u_0\|_{L^2(\mathbb{T}^d)}.$$

The estimate follows directly from discrete paraboloid restriction via Bourgain–Demeter $\ell^2$ decoupling after rescaling time by $2\pi$.

## Depends on

None.

## Proof depends on

- [Discrete Fourier restriction on the paraboloid via decoupling](../fourier-decoupling/discrete-paraboloid-restriction-decoupling.md)

## Remarks

In the special case $d = 1$ and $p = 4$, Bourgain (1993) proved the stronger lossless $L^4(\mathbb{T} \times [0, 1])$ bound $\|e^{it\Delta} u_0\|_{L^4} \le C \|u_0\|_{L^2}$ directly by counting integer solutions to $k_1 + k_2 = k_3 + k_4$ and $k_1^2 + k_2^2 = k_3^2 + k_4^2$.

## Sources

- J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and applications to nonlinear evolution equations, Part I: Schrödinger equations*, Geom. Funct. Anal. 3(2) (1993), 107–156, Propositions 2.1 and 3.1, [DOI: 10.1007/bf01896020](https://doi.org/10.1007/bf01896020).
- J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. 182(1) (2015), 351–389, Theorem 2.4, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
