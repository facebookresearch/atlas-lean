# RC-weighted integrated squared voltage gain

The gain of a filter may vary with frequency. The quantity that weights a resistor's thermal voltage noise is an integral of **squared voltage gain**, not a peak gain or the width between two cutoff frequencies.

**Definition.** Let $R>0$ be a resistance in ohms and $C>0$ a shunt capacitance in farads. For frequency $f\geq0$ in hertz, let $g(f)\geq0$ be the dimensionless ratio of output to input RMS voltage of the amplifier and filter, measured *downstream* of the shunt. Assume $g$ is measurable and the following nonnegative integral is finite. Define

$$
G(R,C,g)=\int_0^\infty \frac{g(f)^2}{1+(2\pi fRC)^2}\,df.
$$

The denominator accounts for the shunt once; it must not already be included in $g$. Since $RC$ is a time, $2\pi fRC$ is dimensionless and $G$ is in hertz. A gain of two multiplies the integrand by four relative to a gain of one over the same band. This definition does not identify a sampled calibration curve with the true gain.

## Depends on

None.

## Proof depends on

None.

## Sources

- MIT Department of Physics, [*Johnson Noise and Shot Noise*](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/26a060b7d4f0e546a3f9648bababf994_MIT8_13-14F16-S17exp43.pdf), §II.2, Eqs. (10) and (13), pp. 4–5: RMS voltage gain and its integral weighted by the cable capacitance.
