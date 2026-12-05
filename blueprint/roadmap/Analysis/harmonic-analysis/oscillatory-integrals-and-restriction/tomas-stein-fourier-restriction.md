# Tomas–Stein Fourier restriction theorem

For any compact smooth hypersurface $S \subset \mathbb{R}^d$ ($d \ge 2$) with nowhere-vanishing Gaussian curvature, the Fourier extension operator maps $L^2(S, \sigma)$ boundedly into $L^q(\mathbb{R}^d)$ for every $q \ge 2(d+1)/(d-1)$.

Let $d \ge 2$, let $S \subset \mathbb{R}^d$ be a compact smooth hypersurface whose Gaussian curvature is nonzero at every point of $S$, and let $d\sigma = \beta\,d\mathcal{H}^{d-1}|_S$ with $\beta \in C_c^\infty(S; [0, \infty))$. Set the critical Tomas–Stein exponents

$$q_d = \frac{2(d+1)}{d-1}, \qquad p_d = \frac{2(d+1)}{d+3}.$$

Then for every $q \in [q_d, \infty]$ there exists a constant $C = C(S, \sigma, q) > 0$ such that for all $g \in L^2(S, \sigma)$,

$$\|E_S g\|_{L^q(\mathbb{R}^d)} \le C \|g\|_{L^2(S, \sigma)}.$$

Equivalently, by duality, for every $p \in [1, p_d]$ there exists $C > 0$ such that every Schwartz function $f \in \mathcal{S}(\mathbb{R}^d)$ satisfies

$$\|\widehat{f}|_S\|_{L^2(S, \sigma)} \le C \|f\|_{L^p(\mathbb{R}^d)}.$$

The proof passes via the $T T^*$ argument to the convolution operator $f \mapsto f * \widehat{\sigma}$ from $L^{p_d}$ to $L^{p_d'}$, decomposes $\widehat{\sigma}$ dyadically in space using the stationary-phase decay $|\widehat{\sigma}(x)| \lesssim (1 + |x|)^{-(d-1)/2}$, and interpolates the resulting $L^1 \to L^\infty$ spatial bounds against $L^2 \to L^2$ Fourier-side bounds (Tomas proved the strict range $p < p_d$; Stein established the endpoint $p = p_d$).

## Depends on

- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)

## Proof depends on

- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)
- [Higher-dimensional stationary phase estimate](stationary-phase-nondegenerate-decay.md)
- [Littlewood–Paley dyadic projections and square function](littlewood-paley-projections.md)
- [Convolution theorem](../fourier-transform/convolution-theorem.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Remarks

In dimension $d = 3$, the $L^2(\mathbb{S}^2) \to L^4(\mathbb{R}^3)$ endpoint corresponds to [Stein Tomas L2 Estimate](../../not-yet-classified/sphere-restriction-exponent/stein-tomas-l2-estimate.md), and the general restriction hierarchy connects directly to [Bochner Riesz Conjecture](../../not-yet-classified/bochner-riesz-critical-exponent3-d/bochner-riesz-conjecture.md) and [Spherical extension in the strict mixed-norm range](../fourier-transform/restriction-and-smoothing/spherical-extension-strict-mixed-range.md).

## Sources

- P. A. Tomas, *A restriction theorem for the Fourier transform*, Bull. Amer. Math. Soc. 81(2) (1975), 477–478, [DOI: 10.1090/s0002-9904-1975-13790-6](https://doi.org/10.1090/s0002-9904-1975-13790-6).
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press (1993), Ch. IX, §2, Theorem 2, pp. 386–390, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929).
