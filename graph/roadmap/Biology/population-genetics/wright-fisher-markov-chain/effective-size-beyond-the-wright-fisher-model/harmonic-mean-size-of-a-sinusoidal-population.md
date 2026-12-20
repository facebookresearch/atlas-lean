# Harmonic-mean effective size of a sinusoidally varying population

Let $N > 0$ be a reference size, $0 \le \varepsilon < 1$ an amplitude and $\omega > 0$ a frequency, and let a population have size $N x(t)$ at time $t \ge 0$ before the present, measured in units of $N$ generations, where

$$x(t) = 1 + \varepsilon \sin(\omega t) .$$

Its [cumulative coalescence intensity](../../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/cum-rate.md) is $\Lambda(t) = \int_0^t x(s)^{-1}\, ds$. Then

$$\lim_{T \to \infty} \frac{\Lambda(T)}{T} = \lim_{T \to \infty} \frac{1}{T} \int_0^T \frac{dt}{1 + \varepsilon \sin(\omega t)} = \frac{1}{\sqrt{1 - \varepsilon^2}} ,$$

whatever the frequency $\omega$. Hence the effective population size given by the long-run harmonic average of the sizes,

$$N_{\mathrm{eff}} = N \Bigl(\lim_{T \to \infty} \frac{1}{T} \int_0^T \frac{dt}{x(t)}\Bigr)^{-1} ,$$

is $N_{\mathrm{eff}} = N \sqrt{1 - \varepsilon^2}$. For $\varepsilon = 0$ the size is constant and $N_{\mathrm{eff}} = N$; the source takes $0 < \varepsilon < 1$.

## Remarks

The source's claims beyond the statement above. The continuous formula for $N_{\mathrm{eff}}$ is the scaled form of the harmonic average $\bigl(\lim_{L \to \infty} L^{-1} \sum_{l=0}^{L-1} N_l^{-1}\bigr)^{-1}$ of the generation sizes $N_l$, with $N_l = N x(t)$ at $t = (l_s - l)/N$ for a sample taken in generation $l_s$ (Eriksson et al., Equations 1, 3 and 4); over a finite horizon this average is the [harmonic mean of the population sizes](../../effective-population-size/harmonic-mean-size.md). For large $\omega$ the clock is close to the shifted linear function $\Lambda(t) \approx t/\sqrt{1 - \varepsilon^2} + \Lambda_0$ with a small offset $\Lambda_0$: the slope, through the effective size, describes the influence of the size changes on the part of the genealogy in the distant past, and the offset describes their influence on the most recent part of the genealogy (Eriksson et al., Equations 36 to 38). In simulations of a population whose carrying capacity oscillates in this way, with samples of size $n = 10$ and $\varepsilon = 0.9$, the scaled total branch length of the genealogy follows the constant-size coalescent law when the oscillation is very slow, follows it with the effective size in place of the size when the oscillation is very fast, and in between has a law that depends on the frequency in a more complicated way (Eriksson et al., Introduction, Equation 2 and Figure 2).

## Depends on

- [Cumulative coalescence intensity](../../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/cum-rate.md)

## Proof depends on

- [Integral of $1/(a + b\cos\theta)$ over a period](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/integral-one-div-add-mul-cos-eq.md)

## Sources

- A. Eriksson, B. Mehlig, M. Rafajlovic and S. Sagitov, The total branch length of sample genealogies in populations of variable size, Genetics 186 (2010), 601–611, Introduction (Equations 1 and 2, Figure 2), the section on coalescent approximation formulas for the moments (Equations 3, 4 and 6), the section on the model with a time-dependent carrying capacity (Equation 27, with $0 < \varepsilon < 1$), and the section comparing numerical simulations with coalescent predictions (Equations 30 and 36–38). <https://doi.org/10.1534/genetics.110.117135>
