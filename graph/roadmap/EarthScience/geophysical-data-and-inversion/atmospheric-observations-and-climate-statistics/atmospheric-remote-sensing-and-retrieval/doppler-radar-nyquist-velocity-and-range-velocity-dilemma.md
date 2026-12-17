# Pulse-Doppler weather radar Nyquist velocity and range–velocity dilemma

In the ideal coherent pulse-Doppler model with uniform pulse repetition frequency $f_r$ and wavelength $\lambda$, ranges are known only modulo $c/(2f_r)$ and radial velocities only modulo $2v_{\max}$ with $v_{\max} = \lambda f_r/4$, so $r_{\max} v_{\max} = c\lambda/8$ for every $f_r$.

**Setting (ideal coherent model).** A stationary monostatic radar transmits identical coherent pulses at uniform times $t_k = k T_r$, $k \in \mathbb{Z}$, with pulse repetition time $T_r = 1/f_r > 0$, wavelength $\lambda > 0$ and propagation speed $c$. A single scatterer at range $r > 0$ moves with constant radial velocity $v_r$ over the pulses used (positive away from the radar). Range migration within the pulse train is neglected (stop-and-hop: the scatterer is treated as fixed during each pulse, and the gate delay as fixed across the train), and the receiver records one complex sample per pulse at the gate delay, for $M \ge 2$ successive pulses; the samples carry an unknown common complex amplitude $\mathcal{A} \ne 0$ (a detectable echo; with $\mathcal{A} = 0$ every velocity gives the same zero samples). Only the phase progression of the samples is used.

**Theorem.**

**1. Range ambiguity.** An echo from range $r$ returns after delay $2r/c$. A delay of at least $T_r$ arrives at or after the next transmission, and the receiver measures delay only modulo $T_r$; hence admissible ranges $r$ and $r + n\,cT_r/2 > 0$, $n \in \mathbb{Z}$, are indistinguishable. Taking the half-open interval $[0, r_{\max})$ with $r_{\max} = c/(2 f_r)$ as the representative set, each echo delay corresponds to exactly one range in it.

**2. Velocity ambiguity.** The pulse-to-pulse phase change of the echo is $\Delta\varphi = -4\pi v_r T_r/\lambda$, so the samples are $s_k = \mathcal{A}\,e^{2\pi \mathrm{i} f_D t_k}$ with Doppler frequency $f_D = -2v_r/\lambda$. Two radial velocities give sample sequences that agree up to the unknown amplitude if and only if they differ by an integer multiple of $2v_{\max}$, where

$$
v_{\max} = \frac{\lambda f_r}{4} .
$$

Taking the half-open interval $[-v_{\max}, v_{\max})$ as the representative set (any half-open interval of length $2v_{\max}$ works equally), each sample sequence corresponds to exactly one velocity in it; a closed interval of that length is not injective, since its endpoints $\pm v_{\max}$ (phase changes $\mp\pi$) give the same samples.

**3. Doppler dilemma.** For every $f_r > 0$,

$$
r_{\max}\, v_{\max} = \frac{c}{2 f_r} \cdot \frac{\lambda f_r}{4} = \frac{c\,\lambda}{8} .
$$

Raising $f_r$ widens the velocity interval and shrinks the range interval in exact proportion.

**Proof.** (1) Successive pulses are $T_r$ apart, so delays are known only modulo $T_r$, that is, ranges modulo $cT_r/2$. (2) Between pulses the two-way path changes by $2 v_r T_r$, a phase change of $-2\pi(2 v_r T_r)/\lambda$ in the convention that an approaching target advances the phase. The samples form a uniformly sampled complex exponential, and [frequencies a multiple of $1/T_r$ apart alias](../../aliasing-of-uniformly-sampled-signals/uniform-samples-aliasing.md). Conversely, since $\mathcal{A} \ne 0$ and $M \ge 2$, the ratio of two successive samples $s_{k+1}/s_k = e^{2\pi \mathrm{i} f_D T_r}$ does not depend on $\mathcal{A}$ and determines $f_D$ modulo $f_r$. A frequency shift of $f_r$ corresponds to a velocity shift of $\lambda f_r/2 = 2 v_{\max}$. (3) Multiply.

**Remarks.** Velocity folding is resolved in practice by unwrapping, staggered or dual pulse repetition frequencies, or range-gate drift over long dwells, all outside this ideal uniform model. Reversing the sign convention for $f_D$ flips the sign of $\Delta\varphi$ but not $v_{\max}$. The echo power at each gate is given by the [Probert–Jones radar equation](probert-jones-weather-radar-equation.md), which plays no role here.

## Depends on

- [Aliasing of complex samples at frequencies a multiple of 1/dt apart](../../aliasing-of-uniformly-sampled-signals/uniform-samples-aliasing.md)

## Proof depends on

- [Aliasing of complex samples at frequencies a multiple of 1/dt apart](../../aliasing-of-uniformly-sampled-signals/uniform-samples-aliasing.md)

## Sources

- R. J. Doviak and D. S. Zrnić, Doppler Radar and Weather Observations, 2nd ed., Academic Press (1993), Section 3.5
- R. E. Rinehart, Radar for Meteorologists, 5th ed., Rinehart Publications (2010), Chapter 6
- R. J. Doviak, D. S. Zrnić, and D. S. Sirmans, Doppler weather radar, Proc. IEEE 67 (1979), 1522–1553, [DOI:10.1109/PROC.1979.11511](https://doi.org/10.1109/PROC.1979.11511)
