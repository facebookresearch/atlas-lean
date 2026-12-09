# Lieb's uncertainty principle for the Short-Time Fourier Transform

For $f, g \in L^2(\mathbb{R}^d)$, Lieb's theorem gives the sharp $L^p(\mathbb{R}^{2d})$ norm bound on the Short-Time Fourier Transform $V_g f$ (equivalently on the cross-ambiguity function $A(f, g)$) for all $p \ge 2$, with equality attained by matched Gaussians.

Let $d \ge 1$ and let $f, g \in L^2(\mathbb{R}^d)$. For every $2 \le p < \infty$,

$$
\iint_{\mathbb{R}^{2d}} |V_g f(x, \omega)|^p\,dx\,d\omega \le \left(\frac{2}{p}\right)^d \bigl(\|f\|_{L^2(\mathbb{R}^d)}\,\|g\|_{L^2(\mathbb{R}^d)}\bigr)^p.
$$

For $1 \le p < 2$, the reverse inequality holds:

$$
\iint_{\mathbb{R}^{2d}} |V_g f(x, \omega)|^p\,dx\,d\omega \ge \left(\frac{2}{p}\right)^d \bigl(\|f\|_{L^2(\mathbb{R}^d)}\,\|g\|_{L^2(\mathbb{R}^d)}\bigr)^p
$$

(with the convention that the left-hand side may be $+\infty$). At $p = 2$, the constant $(2/p)^d$ equals $1$ and both inequalities reduce to Moyal's identity $\|V_g f\|_2 = \|f\|_2 \|g\|_2$. For every $p \ne 2$, equality holds for nonzero $f, g$ if and only if $f$ and $g$ are matched modulated, translated, dilated Gaussians $c_1 \pi(z_1) e^{-\pi \langle A t, t \rangle}$ and $c_2 \pi(z_2) e^{-\pi \langle A t, t \rangle}$ with the same complex symmetric matrix $A$ satisfying $\operatorname{Re}(A) > 0$.

## Expansion

Breaking this result down into elementary prerequisites requires the sharp Beckner–Babenko Hausdorff–Young inequality on $\mathbb{R}^d$ (optimal constant $(q^{1/q}/p^{1/p})^{d/2}$ for $1 \le q \le 2$, $1/p + 1/q = 1$), the sharp Beckner–Brascamp–Lieb Young convolution inequality on $\mathbb{R}^d$, and the tensorization step applying sharp Hausdorff–Young in $\omega$ followed by sharp Young's inequality in $x$ to $V_g f(x, \omega) = \mathcal{F}(f \cdot \overline{T_x g})(\omega)$ (together with the dual argument via Hölder/Moyal for $1 \le p < 2$ and uniqueness of Gaussian maximizers).

## Depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](../time-frequency-representations/moyal-orthogonality-relation.md)
- [Hausdorff–Young inequality for Schwartz functions](../fourier-transform/exists-norm-fourier-to-lp-le-norm-to-lp.md)

## Proof depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](../time-frequency-representations/moyal-orthogonality-relation.md)
- [Hausdorff–Young inequality for Schwartz functions](../fourier-transform/exists-norm-fourier-to-lp-le-norm-to-lp.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)

## Sources

- E. H. Lieb, *Integral bounds for radar ambiguity functions and Wigner distributions*, J. Math. Phys. 31 (1990), 594–599, Theorem 1, [doi:10.1063/1.528894](https://doi.org/10.1063/1.528894).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.3, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
