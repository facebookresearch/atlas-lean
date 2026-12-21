# Phase speed of gravity waves and the shallow-water limit

Fix the depth $H>0$ and gravitational acceleration $g>0$. For the right-moving
travelling waves of the linearised gravity-wave problem, let $\omega(k)$ be the
positive angular frequency at wavenumber $k>0$. The phase speed

$$
c(k)=\frac{\omega(k)}{k}=\sqrt{\frac{g}{k}\tanh(kH)}
$$

is strictly decreasing: if $0<k_1<k_2$, then $c(k_1)>c(k_2)$.

## Depends on

- [Travelling gravity waves in finite depth](travelling-gravity-wave.md)
- [Phase and group velocities](../../../Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

- [Derivative of the hyperbolic tangent](../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Remarks

The source's claims beyond the statement above. Lamb (Art. 229, (7) and the discussion
below it, p. 367) and Tong (§4.1.2, (4.13), p. 118) give the long-wave limit:
as $k\downarrow0$ at fixed $H$, $c(k)$ approaches the
[shallow-water speed](../linear-shallow-water-waves/shallow-water-wave-speed.md)
$\sqrt{gH}$. It is this leading approximation for $kH\ll1$ that is independent of
wavelength, not the finite-depth speed at positive $k$.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb),
  6th ed. (1932), Dover printing (1945), Art. 229, (4)–(7) and the paragraph
  on variation with wavelength, pp. 366–367. Here $H=h$ and the wavelength is $2\pi/k$.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf),
  Cambridge lecture notes, PDF dated 10 June 2026, §4.1.2, (4.11), p. 116,
  the comparison of speeds just before (4.12), p. 117, and (4.13), p. 118.
