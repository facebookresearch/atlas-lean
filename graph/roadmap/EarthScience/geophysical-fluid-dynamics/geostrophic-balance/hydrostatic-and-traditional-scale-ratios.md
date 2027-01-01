# Scale ratios for hydrostatic balance and traditional rotation

Consider stably stratified Boussinesq motion. Take a uniform [buoyancy frequency](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md) $N>0$. Let $D,L>0$ measure vertical and horizontal variations, respectively. Use local axes pointing east, north and up. For spin rate $\Omega>0$ and latitude $-\pi/2<\varphi<\pi/2$, write twice the rotation vector as $(0,F,f)$, where

$$
f=2\Omega\sin\varphi,\qquad F=2\Omega\cos\varphi.
$$

Define the aspect ratio $\delta$ and the ratio $\epsilon$ of rotational to buoyancy frequencies by

$$
\delta=\frac{D}{L},\qquad \epsilon=\frac{|f|}{N}.
$$

For velocity $(u,v,w)$, the traditional approximation splits the Coriolis contribution on the acceleration side of [Euler's momentum law](rotating-euler-centrifugal-potential.md) into a retained term $(-fv,fu,0)$ and an omitted term $(Fw,0,-Fu)$. Given a common speed scale $U>0$ for $u,v$ and a scale $W\ge 0$ for $w$, define the reference magnitudes for this comparison:

$$
A_{\rm retained}=|f|U,\qquad A_{\rm east,omitted}=FW,\qquad A_{\rm up,omitted}=FU.
$$

## Depends on

- [Euler momentum with uniform rotation](rotating-euler-centrifugal-potential.md)
- [Stratification and buoyancy frequency](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For the Fourier mode specified below, the two squared frequencies in Wirth (§5, p. 269, (37)) share the numerator $(N/L)^2+(|f|/D)^2$ in our notation. With $0<\epsilon\ll1$, the ordering $N/L\sim |f|/D$ reads $\delta\sim\epsilon\ll1$ (here $\sim$ denotes comparability). Vallis (author's sample, §2.2.4, p. 20, (2.48); §2.2.7, p. 24, (2.76b)) identifies $D/L\ll1$ as the scale condition motivating hydrostatic balance. For an explicit inertia estimate, use $T\sim L/U$ as the advection time, allow no faster local changes and take $W/U=O(\delta)$ (Vallis, sample (4.19), (4.24)–(4.25); Marshall et al., §2.1, p. 5735). The scale for the material acceleration $D_t w$ is then $WU/L=O(\delta^2 U^2/D)$ (Marshall et al., Appendix, pp. 5750–5751, (A2) and (A2′)). Marshall et al. (§2.1, p. 5735, (1)–(2)) use a buoyancy scale $B>0$ with $W\sim BU/(LN^2)$. They compare $D_t w$ with $B$ through the ratio $\delta^2/\mathrm{Ri}$, with Richardson number $\mathrm{Ri}=(ND/U)^2$. In their vertical equation, which omits Coriolis effects, $\delta^2/\mathrm{Ri}\ll1$ leaves a leading balance between buoyancy and pressure-gradient acceleration after subtracting the resting profile. The traditional approximation separately requires $FU\ll B$ vertically and, for $f\ne0$, $FW/(|f|U)=|\cot\varphi|W/U\ll1$ in the horizontal (Haynes, §9.1(iv), pp. 5–6 (not read; unverified); Vallis, sample (2.46)). The horizontal comparison needs reconsideration at low latitudes: at zero latitude $f=0$ whereas $F=2\Omega$ (Chew, Schlutow and Klein, §1, p. A21-2 and Appendix A, p. A21-20). Wirth (§5, p. 269, (37) and text after (38)) quantifies the hydrostatic step for linear Boussinesq waves with traditional rotation, constant $f,N$ and equal positive viscosity and diffusivity. For a Fourier mode with horizontal wavenumber magnitude $1/L$ and vertical wavenumber magnitude $1/D$, the hydrostatic frequency exceeds the nonhydrostatic one by a factor $\sqrt{1+\delta^2}$. The frequency comparison gives no universal error bound: periodic forcing near resonance can invalidate the approximation (Wirth, §7.3, pp. 274–275). For a separate local approximation to the latitude dependence of $f$, see the [beta-plane layer model](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md).

## Sources

- P. H. Haynes, *Fluid Dynamics of Climate (PHH part)*, Cambridge Part III, 27 November 2020, §8.1, pp. 1–2, (8.2)–(8.3); §9.1(i)–(v), pp. 5–6, through (9.1c) (not read; unverified). We name the two ratios and use magnitudes for scale comparisons, retaining the sign of $f$ in the force components.
- G. K. Vallis, [*Atmospheric and Oceanic Fluid Dynamics*](https://empslocal.ex.ac.uk/people/staff/gv219/aofd/aofd-sample.pdf), 2nd ed., Cambridge University Press (2017). Author's sample, §§2.2.3–2.2.4, pp. 20–21, (2.46)–(2.50) and text after (2.51); §2.2.7, p. 24, (2.76a–b); §4.1.2, pp. 34–35, (4.19), (4.24)–(4.25) and the caveat after (4.25). We use $D$ for Vallis's $H$. The horizontal length $L$ characterises the motion, unlike the radius in (2.76a). We take (4.25) as an upper scale since weak horizontal divergence can reduce $W$ further.
- J. Marshall, C. Hill, L. Perelman and A. Adcroft, [*Hydrostatic, quasi-hydrostatic, and nonhydrostatic ocean modeling*](https://oceans.mit.edu/JohnMarshall/wp-content/uploads/2013/08/Hydrostatic-quasi-hydrostatic-and-nonhyrdostatic-ocean-modelin_38.pdf), J. Geophys. Res. 102 C3 (1997), §2.1, pp. 5734–5735, (1)–(2) and intervening estimates; Appendix, pp. 5750–5751, scaling of $w$ and $D_t$ in (A2) and (A2′). We write $D$ for their $h$, $\delta$ for $\gamma$ and $B$ for the magnitude scale of their buoyancy anomaly.
- R. Chew, M. Schlutow and R. Klein, [*An unstable mode of the stratified atmosphere under the non-traditional Coriolis acceleration*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FFC0AE491BE3425CE829610BCF7A1933/S0022112023004743a.pdf/div-class-title-an-unstable-mode-of-the-stratified-atmosphere-under-the-non-traditional-coriolis-acceleration-div.pdf), J. Fluid Mech. 967 (2023), A21, §1, p. A21-2 and Appendix A, p. A21-20, Fig. 9: the $f,F$ convention and its equatorial implications.
- A. Wirth, [*On the hydrostatic approximation in rotating stratified flow*](https://npg.copernicus.org/articles/32/261/2025/npg-32-261-2025.pdf), Nonlin. Processes Geophys. 32 (2025), §1, p. 262; §2, pp. 263–264; §3, pp. 265–266, (24); §5, p. 269, (37)–(38) and following text; §7.3, pp. 274–275, (73) and discussion. For this example $D,L$ are reciprocal wavenumbers, so $\delta$ denotes Wirth's $\gamma$.
