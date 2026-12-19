# Transmission-preserving bins for a Malkmus band

Fix a homogeneous path without scattering and an absorber amount $u>0$. For a single Malkmus band, let $S>0$ and $B>0$ parametrise line strength and line half-width, respectively. For absorption coefficient $k>0$ the model density is

$$
f(k)=\frac{\sqrt{BS}}{2k^{3/2}}
\exp\!\left[\frac{\pi B}{4}\left(2-\frac{S}{k}-\frac{k}{S}\right)\right].
$$

Choose any integer $n\geq 1$ and cut points $0=b_0<b_1<\cdots<b_n=+\infty$, with finite interior cuts. For each $i=1,\ldots,n$ let $I_i=(b_{i-1},b_i]$ within the positive real axis, so the last bin includes the whole remaining tail. Write

$$
\Delta g_i=\int_{I_i}f(k)\,dk,\qquad
\Delta h_i=\int_{I_i}f(k)e^{-ku}\,dk,\qquad
\bar k_i(u)=\frac{1}{u}\log\frac{\Delta g_i}{\Delta h_i}.
$$

Here the integrals are with respect to Lebesgue measure and $\log$ is natural. With these coefficients evaluated at the **same** $u$ as the transmission, the finite sum preserves the band transmission exactly:

$$
\sum_{i=1}^n \Delta g_i\, e^{-\bar k_i(u)u}
=\int_0^\infty f(k)e^{-ku}\,dk.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. A. Lacis and V. Oinas, [*A Description of the Correlated k Distribution Method for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in Vertically Inhomogeneous Atmospheres*](https://www.giss.nasa.gov/pubs/docs/1991/1991_Lacis_la01100t.pdf), J. Geophys. Res. 96 (1991), §§2.1–2.2, p. 9033, (7) and (9); §3.1, p. 9036, (17)–(18); §3.4, pp. 9037–9038, (23), (25)–(27) and the text following (27). The right side uses their integral (7) for the transmission in (27). The cuts are in coefficient space rather than cumulative probability; endpoint assignment is a convention here. The logarithmic formula (26) is for positive $u$, not the limiting prescription (28).
