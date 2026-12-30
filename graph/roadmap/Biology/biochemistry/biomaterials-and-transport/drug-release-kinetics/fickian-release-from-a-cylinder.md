# Fickian release from a cylinder into a perfect sink

For a uniformly loaded cylinder, the fraction remaining when both ends and the curved side are exposed to a perfect sink is the product of two fractions: the one for radial diffusion alone and the one for a slab as thick as the cylinder is tall.

Fix a radius $R>0$, height $H>0$, uniform initial dissolved concentration $c_i>0$ and constant diffusivity $D>0$, the same in both directions. The cylinder does not swell or erode. Write $u=c/c_i$ for its axisymmetric relative concentration, with radius coordinate $r$ and axial coordinate $z$. For $0<r<R$, $0<z<H$ and $t>0$, take

$$
u_t=D\left(u_{rr}+\frac{1}{r}u_r+u_{zz}\right),\qquad
u(R,z,t)=u(r,0,t)=u(r,H,t)=0,\qquad u_r(0,z,t)=0.
$$

Take $u$ and its first time and first and second spatial derivatives continuous up to the spatial boundary for positive times, with $u\to 1$ in $L^2(r\,dr\,dz)$ as $t\downarrow0$. The released fraction of the initial mass $\pi R^2 H c_i$ is

$$
F_{R,H}(t)=1-\frac{2}{R^2 H}\int_0^H\int_0^R u(r,z,t)\,r\,dr\,dz.
$$

For an infinite cylinder with no axial variation, omit $z$, the end conditions and the axial derivative. Use the same regularity and initial condition with measure $r\,dr$. Write $F_R(t)$ for the corresponding fraction per unit length, $1-(2/R^2)\int_0^R u(r,t)\,r\,dr$.

Let $q_1<q_2<\cdots$ be the positive zeros of the Bessel function $J_0$ of the first kind. Write $S_H(t)$ for the fraction **remaining** in the [slab](fickian-release-from-a-slab.md) of full thickness $H$ with the same $D$, uniform loading and zero sink concentration on both faces. Then for every $t>0$,

$$
\begin{aligned}
1-F_R(t)&=4\sum_{j=1}^\infty\frac{e^{-q_j^2Dt/R^2}}{q_j^2},\\
1-F_{R,H}(t)&=(1-F_R(t))S_H(t).
\end{aligned}
$$

At each fixed $t>0$ and $R>0$, these formulas give $\lim_{H\to\infty}F_{R,H}(t)=F_R(t)$.

## Depends on

- [Bessel function of the first kind](../../../../Analysis/special-functions/bessel-functions/bessel-j.md)
- [Fickian release from a slab into a perfect sink](fickian-release-from-a-slab.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Completeness of $L^p$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Almost-everywhere differentiation of an indefinite integral](../../../../MeasureTheory/differentiation-of-measures/real-line-differentiation/ae-has-deriv-at-integral-iic.md)
- [Arzelà–Ascoli on the unit interval](../../../../Probability/convergence-of-measures/tightness-in-c-0-1-from-a-modulus-of-continuity/is-compact-closure-of-bounded-equicontin.md)
- [Spectral theorem for compact self-adjoint operators](../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)
- [Differentiation under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fickian release from a slab into a perfect sink](fickian-release-from-a-slab.md)

## Expansion

Separate the completeness and mass weights of the radial modes from the axial slab problem and the limit at fixed time as the height tends to infinity.

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, [*Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems*](https://doi.org/10.3390/pharmaceutics11030140), *Pharmaceutics* 11(3), 140 (2019), PMC6471682.1, §2.6.4, assumptions preceding Eq. (23) and the finite-cylinder series there; §3.2.1, Eq. (38) and the definitions of $q_j$, $R$ and $H$ immediately following it. The comparison with the purely radial problem and the long-cylinder limit under the stated solution convention are derived here.
