# Discrete Fourier restriction on the paraboloid via decoupling

Applying Bourgain–Demeter $\ell^2$ decoupling to lattice points on the paraboloid yields sharp $L^p(\mathbb{T}^d \times \mathbb{T})$ bounds for quadratic exponential sums with arbitrary complex coefficients.

Let $d \ge 1$ and $N \ge 1$ be integers, and let $(a_k)_{k \in \mathbb{Z}^d,\ |k| \le N}$ be any family of complex numbers. Define the periodic exponential sum on $\mathbb{T}^d \times \mathbb{T}$ (where $\mathbb{T} = \mathbb{R}/\mathbb{Z}$) by

$$F(x, t) = \sum_{\substack{k \in \mathbb{Z}^d \\ |k| \le N}} a_k e^{2\pi i (k \cdot x + |k|^2 t)}.$$

Then for every $p \ge \frac{2(d+2)}{d}$ and every $\varepsilon > 0$ there exists a constant $C_{\varepsilon, d, p} > 0$ independent of $N$ and $(a_k)$ such that

$$\|F\|_{L^p(\mathbb{T}^d \times \mathbb{T})} \le C_{\varepsilon, d, p} N^{\frac{d}{2} - \frac{d+2}{p} + \varepsilon} \left( \sum_{|k| \le N} |a_k|^2 \right)^{1/2}.$$

The proof rescales $(x, t) \mapsto (Nx, N^2 t)$ so that the lattice frequencies $(k/N, |k/N|^2)$ lie in distinct $N^{-1}$-caps of the $N^{-2}$-neighborhood of $\mathbb{P}^d \subset \mathbb{R}^{d+1}$, multiplies by a rapidly decaying spatial weight on a box of side $N^2$, and invokes paraboloid $\ell^2$ decoupling at scale $\delta = N^{-2}$.

## Depends on

None.

## Proof depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid](bourgain-demeter-paraboloid-decoupling.md)

## Expansion

Derived here, not stated in the source (Bourgain–Demeter Theorem 2.4 covers only $p \ge \frac{2(d+2)}{d}$): for $2 \le p \le \frac{2(d+2)}{d}$, since $\mathbb{T}^d \times \mathbb{T}$ has measure $1$, the endpoint bound gives

$$\|F\|_{L^p(\mathbb{T}^d \times \mathbb{T})} \le C_{\varepsilon, d, p} N^\varepsilon \left( \sum_{|k| \le N} |a_k|^2 \right)^{1/2}.$$

## Sources

- J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. 182(1) (2015), 351–389, Theorem 2.4, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
