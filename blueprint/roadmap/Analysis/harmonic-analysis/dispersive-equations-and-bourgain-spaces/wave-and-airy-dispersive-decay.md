# Dispersive decay for the wave and Airy propagators

Stationary phase and Van der Corput estimates yield sharp $L^1 \to L^\infty$ dispersive decay rates $|t|^{-(d-1)/2}$ for frequency-localized wave solutions on $\mathbb{R}^d$ ($d \ge 2$) and $|t|^{-1/3}$ for the Airy group on $\mathbb{R}$.

Consider the half-wave propagator $e^{it\sqrt{-\Delta}}$ on $\mathbb{R}^d$ ($d \ge 2$) and the one-dimensional Airy propagator $e^{-t\partial_x^3}$ on $\mathbb{R}$, defined on Schwartz functions by

$$\widehat{e^{it\sqrt{-\Delta}} u_0}(\xi) = e^{2\pi i t |\xi|} \widehat{u_0}(\xi), \qquad \widehat{e^{-t\partial_x^3} u_0}(\xi) = e^{8\pi^3 i t \xi^3} \widehat{u_0}(\xi)$$

(the latter equivalent up to unitary Fourier normalization to the Airy solution of $\partial_t u + \partial_x^3 u = 0$).

1. **Wave dispersive decay ($d \ge 2$):** For the unit-scale Littlewood–Paley projection $\dot{P}_0$, there exists $C_d > 0$ depending only on $d$ and the cutoff $\varphi$ such that for all $t \in \mathbb{R}$ and all $u_0 \in \mathcal{S}(\mathbb{R}^d)$,

$$\|e^{it\sqrt{-\Delta}} \dot{P}_0 u_0\|_{L^\infty(\mathbb{R}^d)} \le C_d (1 + |t|)^{-(d-1)/2} \|u_0\|_{L^1(\mathbb{R}^d)}.$$

2. **Airy dispersive decay ($d = 1$):** There exists an absolute constant $C > 0$ such that for all $t \in \mathbb{R} \setminus \{0\}$ and all $u_0 \in \mathcal{S}(\mathbb{R})$,

$$\|e^{-t\partial_x^3} u_0\|_{L^\infty(\mathbb{R})} \le C |t|^{-1/3} \|u_0\|_{L^1(\mathbb{R})}.$$

The wave decay exponent $(d-1)/2$ reflects the $d-1$ nonvanishing principal curvatures of the unit sphere $\mathbb{S}^{d-1}$ via stationary phase, whereas the Airy exponent $1/3$ follows from the $k = 3$ Van der Corput lemma applied to the cubic phase $\phi(\xi) = 8\pi^3 t \xi^3 + 2\pi x \xi$.

## Depends on

- [Littlewood–Paley dyadic projections and square function](../oscillatory-integrals-and-restriction/littlewood-paley-projections.md)
- [Fourier solution of the Airy equation](../../partial-differential-equations/airy-equation-and-kato-smoothing/airy-solution.md)

## Proof depends on

- [Littlewood–Paley dyadic projections and square function](../oscillatory-integrals-and-restriction/littlewood-paley-projections.md)
- [Van der Corput oscillatory integral lemma](../oscillatory-integrals-and-restriction/van-der-corput-oscillatory-integral-lemma.md)
- [Higher-dimensional stationary phase estimate](../oscillatory-integrals-and-restriction/stationary-phase-nondegenerate-decay.md)
- [Fourier solution of the Airy equation](../../partial-differential-equations/airy-equation-and-kato-smoothing/airy-solution.md)
- [Convolution theorem](../fourier-transform/convolution-theorem.md)

## Sources

- T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, AMS CBMS 106 (2006), §2.2 and §4.1, [DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106).
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press (1993), Ch. VIII, §1–2, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929).
- C. E. Kenig, *Oscillatory Integrals and Non-Linear Dispersive Equations*, in *Essays on Fourier Analysis in Honor of Elias M. Stein*, Princeton University Press (1995), 268–285, [DOI: 10.1515/9781400852949.268](https://doi.org/10.1515/9781400852949.268).
