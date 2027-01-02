# Short-time Fickian release from slabs, cylinders and spheres

With uniform loading and a perfect sink, the fraction released grows like $\sqrt t$ at short times for all three shapes. Exposing the ends of a cylinder changes even the leading coefficient.

Take a body of fixed shape and size with uniform initial dissolved concentration $c_i>0$, constant diffusivity $D>0$ and zero concentration on every exposed surface. Write $F(t)=M_t/M_\infty$ for the amount released by time $t>0$ divided by the initial amount, measured per unit area for the slab and per unit length for the infinite cylinder. Use the exact release series for each geometry:

- $F_{\mathrm{slab}}$: slab of full thickness $2\ell$ with both faces exposed;
- $F_R$: infinite circular cylinder of radius $R$, with radial diffusion only;
- $F_{\mathrm{sphere}}$: sphere of radius $R$;
- $F_{R,H}$: circular cylinder of radius $R$ and full height $H$, with the side and both ends exposed.

Keep all dimensions positive and fixed. With $h=\sqrt{Dt}$, as $t\downarrow0$ the fractions satisfy

$$
\begin{aligned}
F_{\mathrm{slab}}(t)&=\frac{2h}{\sqrt{\pi}\,\ell}+O(h^3),\\
F_R(t)&=\frac{4h}{\sqrt{\pi}\,R}-\frac{h^2}{R^2}+O(h^3),\\
F_{\mathrm{sphere}}(t)&=\frac{6h}{\sqrt{\pi}\,R}-\frac{3h^2}{R^2}+O(h^3),\\
F_{R,H}(t)&=\frac{4h}{\sqrt{\pi}}\left(\frac1R+\frac1H\right)
-\left(\frac1{R^2}+\frac{16}{\pi RH}\right)h^2+O(h^3).
\end{aligned}
$$

In particular, if $A$ is the coefficient of $h$ in the relevant line, then $F(t)/(k t^{1/2})\to1$ for $k=A\sqrt D$. This is a limit at zero, not an exponent fitted over a finite release interval.

## Depends on

- [Fickian release from a slab into a perfect sink](fickian-release-from-a-slab.md)
- [Fickian release from a cylinder into a perfect sink](fickian-release-from-a-cylinder.md)
- [Fickian release fraction for a sphere in a perfect sink](fickian-release-fraction-for-a-sphere.md)
- [Big O along a filter](../../../../Analysis/asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Completeness of $L^p$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Almost-everywhere differentiation of an indefinite integral](../../../../MeasureTheory/differentiation-of-measures/real-line-differentiation/ae-has-deriv-at-integral-iic.md)
- [Arzelà–Ascoli on the unit interval](../../../../Probability/convergence-of-measures/tightness-in-c-0-1-from-a-modulus-of-continuity/is-compact-closure-of-bounded-equicontin.md)
- [Spectral theorem for compact self-adjoint operators](../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)
- [Bessel function of the first kind](../../../../Analysis/special-functions/bessel-functions/bessel-j.md)
- [Differentiation under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The error-function profile solves the diffusion equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-pde.md)
- [Surface value of the profile](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-surface.md)
- [Spatial derivative of the profile](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-xderiv-value.md)
- [Derivative of the complementary error function](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-deriv.md)
- [Nonnegativity of the complementary error function](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-nonneg.md)
- [Gaussian bound on the complementary error function](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-le-gauss.md)
- [Gaussian integral](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Expansion

Separate the radial spectral weights for the three geometries, the integrated error bound for the half-line approximation and the two moments of its profile. Include the contribution of the end faces to both orders for a finite cylinder.

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, [*Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems*](https://doi.org/10.3390/pharmaceutics11030140), *Pharmaceutics* 11(3), 140 (2019), PMC6471682.1: §2.5.1, Eq. (16) and the sink convention after Eq. (17), for the slab; §3.2.2, Eq. (39), for the sheet series with full thickness as length parameter; §§2.6.2–2.6.3, Eq. (22) and the spherical assumptions; §2.6.4, Eq. (23), and §3.2.1, Eq. (38), for the cylinder and its radial factor; §3.2.2, Eq. (40) and the fractional power law after Eq. (41), for the exponent convention. The short-time expansions and limiting power laws are derived here.
