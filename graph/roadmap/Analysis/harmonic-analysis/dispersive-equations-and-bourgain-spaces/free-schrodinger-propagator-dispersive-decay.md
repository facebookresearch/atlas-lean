# Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay

The free Schrödinger group $e^{it\Delta}$ on $\mathbb{R}^d$ ($d \ge 1$) is unitary on $L^2(\mathbb{R}^d)$ and satisfies the dispersive decay estimate $\|e^{it\Delta} u_0\|_{L^\infty} \le (4\pi |t|)^{-d/2} \|u_0\|_{L^1}$ for $t \neq 0$.

Let $d \ge 1$. On the Schwartz space $\mathcal{S}(\mathbb{R}^d)$, define the free Schrödinger propagator $e^{it\Delta}$ for $t \in \mathbb{R}$ by the Fourier multiplier

$$\widehat{e^{it\Delta} u_0}(\xi) = e^{-4\pi^2 i t |\xi|^2} \widehat{u_0}(\xi),$$

so that $u(t, x) = (e^{it\Delta} u_0)(x)$ solves $i\partial_t u + \Delta u = 0$ with $u(0, \cdot) = u_0$.

Then $e^{it\Delta}$ extends to a strongly continuous one-parameter group of unitary operators on $L^2(\mathbb{R}^d)$, and for every $t \in \mathbb{R} \setminus \{0\}$ and $u_0 \in \mathcal{S}(\mathbb{R}^d)$ it admits the explicit oscillatory kernel representation

$$(e^{it\Delta} u_0)(x) = (4\pi i t)^{-d/2} \int_{\mathbb{R}^d} e^{i |x - y|^2 / (4t)} u_0(y)\,dy,$$

where $(4\pi i t)^{-d/2}$ takes the principal branch with argument $-\frac{\pi d}{4} \mathrm{sgn}(t)$. Taking absolute values yields the $L^1 \to L^\infty$ dispersive decay estimate

$$\|e^{it\Delta} u_0\|_{L^\infty(\mathbb{R}^d)} \le (4\pi |t|)^{-d/2} \|u_0\|_{L^1(\mathbb{R}^d)} \qquad (t \neq 0),$$

and interpolation with $L^2$ unitarity gives for all $2 \le p \le \infty$ (with $1/p + 1/p' = 1$)

$$\|e^{it\Delta} u_0\|_{L^p(\mathbb{R}^d)} \lesssim_{d,p} |t|^{-d(1/2 - 1/p)} \|u_0\|_{L^{p'}(\mathbb{R}^d)}.$$

*Formalization note.* The Lean statement defines $e^{it\Delta}$ on Schwartz functions by the Fourier multiplier $\exp(-4\pi^2 i t|\xi|^2)$ and states the kernel formula and the exact $L^1 \to L^\infty$ estimate only for Schwartz initial data $u_0 \in \mathcal{S}(\mathbb{R}^d)$. The $L^{p'} \to L^p$ bound is stated as: for each conjugate pair with $2 \le p \le \infty$ and each $t \neq 0$ there is a bounded complex linear map $L^{p'} \to L^p$ that agrees with the propagator on Schwartz data and satisfies the displayed bound with a positive constant depending only on $d$ and $p$. It also states that the propagator solves $i\partial_t u + \Delta u = 0$ pointwise and extends to a strongly continuous unitary group on $L^2$; the derivations sketched above, taking absolute values in the kernel formula and interpolating with $L^2$ unitarity, are not stated.

## Expansion

Statement prerequisites:

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

Proof prerequisites:

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)
- [Convolution theorem](../fourier-transform/convolution-theorem.md)

## Sources

- T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, AMS CBMS 106 (2006), §2.2, (2.11)–(2.14), [DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106).
