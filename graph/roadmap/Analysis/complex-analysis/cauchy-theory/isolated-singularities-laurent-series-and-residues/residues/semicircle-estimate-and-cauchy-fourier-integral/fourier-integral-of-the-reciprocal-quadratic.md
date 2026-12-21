# Fourier integral of the reciprocal quadratic

For every real $a>0$ and every real frequency $s$, the whole-line integral of $1/(x^2+a^2)$ against the positive-sign exponential has value

$$
\int_{-\infty}^{\infty}\frac{e^{isx}}{x^2+a^2}\,dx=\frac{\pi}{a}\,e^{-a|s|}.
$$

The integral is the ordinary improper integral (the sum of the two half-line integrals), with no $2\pi$ factor in the exponent. In particular the value at $s=0$ is $\pi/a$.

## Depends on

- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the two half-line integrals are limits of integrals over finite real intervals.
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): for the integrable complex-valued kernel the integral can also be read with respect to real Lebesgue measure.

## Proof depends on

- [Residue of $f/g$ at a simple zero of $g$](../residue-of-a-quotient-at-a-simple-zero.md): gives the residue at the upper-half-plane pole.
- [Exponential damping on an upper semicircle](exponential-damping-on-an-upper-semicircle.md): for $s>0$ and $R>a$ the amplitude is bounded by $1/(R^2-a^2)$, so the upper arc integral tends to zero.
- [Residue theorem for a simple closed curve](../../residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): the positively oriented upper half-disc encloses only $ia$, where the residue is $e^{-as}/(2ia)$.
- [Arctangent integral](../../../contour-integrals-over-rectangles/integral-div-add-sq.md): at zero frequency, the arctangent evaluation on finite intervals gives the whole-line value.
- [Conjugate symmetry of the Fourier transform of a real signal](../../../../../control-theory/transfer-functions-and-feedback/signals-and-linear-systems/fourier-neg-eq-conj-of-real.md): for the real integrable amplitude, changing $s$ to $-s$ conjugates the integral; the linked convention has $\xi=-s/(2\pi)$.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [section 8, “Applications of Cauchy’s Residue Theorem”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S8_0708.pdf#page=3), first example, upper semicircle and residue calculation on printed p. 82; the two frequency signs and the zero-frequency statement on p. 83.

## Related topics

- [Lorentzian evaluation](../../../../../../Biology/mathematical-neuroscience/oscillators-populations-and-mean-field-models/ott-antonsen-ansatz-for-the-continuum-kuramoto-m/integral-mul-lorentzian.md): the general lower-half-plane evaluation specializes to the normalized Fourier integral; the proof here uses Wilkins’s upper semicircle.
- [Cauchy sample-mean invariance and absence of finite moments](../../../../../../ComputerScience/machine-learning/distribution-shift-and-robustness/heavy-tailed-robust-estimation/cauchy-block-mean-invariance-and-mom-failure.md): that page uses the standard Cauchy characteristic function $e^{-|s|}$ as input to sample-mean invariance. Scaling $x=ay$ gives the same transform as this contour calculation.
- [Fourier integral at an inverse continuous character](../../../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): the positive-sign convention here corresponds to the conjugate character for $x\mapsto e^{-isx}$.
- [Sokhotski–Plemelj identity and Fourier transforms of $(x \pm i0)^{-1}$](../../../../../distributions/wavefront-sets-worked-capstone/sokhotski-plemelj-identity-and-fourier-transform.md): the shifted linear Cauchy kernels have one-sided distributional Fourier transforms, a different result.
- [Lorentzian red-noise power spectrum of the Hasselmann model](../../../../../../EarthScience/atmosphere-and-climate/stochastic-climate-models/hasselmann-red-noise-power-spectrum.md): the Fourier transform in the other direction appears as a Lorentzian spectrum.
