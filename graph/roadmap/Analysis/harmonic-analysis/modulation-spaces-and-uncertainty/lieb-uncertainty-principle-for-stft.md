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

Here $\pi(z)=M_\eta T_u$ for $z=(u,\eta)\in\mathbb R^{2d}$ denotes translation by $u$ followed by modulation at frequency $\eta$. The constants $c_1,c_2$ are nonzero complex scalars, $z_1,z_2$ are independent shifts, and $\langle At,t\rangle=t^{\mathsf T}At$ for real $t$. The real part of $A$ is positive definite.

## Expansion

- The sharp Beckner–Babenko Hausdorff–Young inequality on $\mathbb R^d$ for the forward and inverse transforms with frequency factor $2\pi$, with constant $(r^{1/r}/s^{1/s})^{d/2}$ for $1\le r\le 2$ and $1/r+1/s=1$ (constant $1$ for $r=1$, $s=\infty$), and the equality cases for $1<r<2$.
- The sharp Beckner–Brascamp–Lieb convolution inequality for $p>2$ and the reverse Young inequality for $1<p<2$, with both input exponents $2/q$ and output exponent $p-1$, where $q=p/(p-1)$, including the equality cases for nonnegative functions.
- The sharp frequency-slice estimates for $V_g f(x,\cdot)$ in terms of the $L^q$ norm of $f\,\overline{T_xg}$, including the almost-everywhere equality conditions in each range.
- Continuity of the STFT moments from the right at $p=1$ for integrable transforms, and the equality classification at $p=1$.
- Local STFT moments under common linear dilations and quadratic phases.
- Rigidity of quadratic phases for translated products on a set of shifts of positive measure.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): moments with values in $[0,+\infty]$.
- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Ambiguity function and symplectic Fourier duality](../time-frequency-representations/ambiguity-function-and-symplectic-fourier-transform.md): the cross-ambiguity function.
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md): the condition on $\operatorname{Re} A$.

## Proof depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md): the Fourier integral at fixed $x$ and the uniform bound.
- [Ambiguity function and symplectic Fourier duality](../time-frequency-representations/ambiguity-function-and-symplectic-fourier-transform.md): equality of the two magnitudes.
- [Moyal orthogonality relation for the Short-Time Fourier Transform](../time-frequency-representations/moyal-orthogonality-relation.md): the case $p=2$.
- [Almost everywhere measurability of the convolution of nonnegative functions](../../../MeasureTheory/integration/convolution/aemeasurable-lconvolution.md): measurability of the convolution of $|f|^q$ and $|g(-\cdot)|^q$.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): the two orders of integration for nonnegative moments.
- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): convergence of integrals at the lower endpoint.
- [Steinhaus's theorem for difference sets](steinhaus-difference-sets.md): a neighbourhood of zero in the difference set of a positive-measure set of shifts.
- [Existence and uniqueness of the Cholesky factorization](../../../LinearAlgebra/matrix-decompositions/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md): a real factor of $\operatorname{Re} A$.
- [Gaussian-window STFT of time-frequency shifted Gaussians](gaussian-stft-phase-space-localization.md): the standard Gaussian moment.
- [Pushforward of Haar measure by an invertible linear map](linear-pushforward-of-haar-measure.md): the volume factors of linear changes of variables in signal space and phase space.
- [Time-frequency covariance of the Short-Time Fourier Transform](../time-frequency-representations/stft-covariance-property.md): shifts of the signal and window.

## Related topics

- [Hausdorff–Young inequality for Schwartz functions](../fourier-transform/exists-norm-fourier-to-lp-le-norm-to-lp.md): a bound with an unspecified constant, not the sharp inequality.
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md): the scalar quadratic case.

## Sources

- E. H. Lieb, *Integral bounds for radar ambiguity functions and Wigner distributions*, J. Math. Phys. 31 (1990), 594–599, [doi:10.1063/1.528894](https://doi.org/10.1063/1.528894), Theorem 1 (not read; unverified).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1), Chapter 3, §3.3 (not read; unverified).
