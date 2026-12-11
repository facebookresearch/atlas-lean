# Tomas–Stein Fourier restriction theorem

For any compact smooth hypersurface $S \subset \mathbb{R}^d$ ($d \ge 2$) with nowhere-vanishing Gaussian curvature, the Fourier extension operator maps $L^2(S, \sigma)$ boundedly into $L^q(\mathbb{R}^d)$ for every $q \ge 2(d+1)/(d-1)$.

Let $d \ge 2$, let $S \subset \mathbb{R}^d$ be a compact smooth hypersurface whose Gaussian curvature is nonzero at every point of $S$, and let $d\sigma = \beta\,d\mathcal{H}^{d-1}|_S$ with $\beta \in C_c^\infty(S; [0, \infty))$. Set the critical Tomas–Stein exponents

$$q_d = \frac{2(d+1)}{d-1}, \qquad p_d = \frac{2(d+1)}{d+3}.$$

Then for every $q \in [q_d, \infty]$ there exists a constant $C = C(S, \sigma, q) > 0$ such that for all $g \in L^2(S, \sigma)$,

$$\|E_S g\|_{L^q(\mathbb{R}^d)} \le C \|g\|_{L^2(S, \sigma)}.$$

Equivalently, by duality, for every $p \in [1, p_d]$ there exists $C > 0$ such that every Schwartz function $f \in \mathcal{S}(\mathbb{R}^d)$ satisfies

$$\|\widehat{f}|_S\|_{L^2(S, \sigma)} \le C \|f\|_{L^p(\mathbb{R}^d)}.$$

Tomas proved the range $p < p_d$ and Stein the endpoint $p = p_d$.

## Depends on

- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)

## Proof depends on

- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)
- [Stationary phase asymptotic expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)
- [Littlewood–Paley dyadic projections and square function](littlewood-paley-projections.md)
- [Convolution theorem](../fourier-transform/convolution-theorem.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- P. A. Tomas, *A restriction theorem for the Fourier transform*, Bull. Amer. Math. Soc. 81(2) (1975), 477–478, [DOI: 10.1090/s0002-9904-1975-13790-6](https://doi.org/10.1090/s0002-9904-1975-13790-6).
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press (1993), Ch. IX, §2, Theorem 2, pp. 386–390, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929).
