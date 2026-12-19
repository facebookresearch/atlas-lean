# Englman-Jortner Energy Gap Law

In the weak-coupling limit, the radiationless rate between displaced harmonic surfaces decreases almost exponentially with the electronic energy gap, with a logarithmically growing exponent coefficient set by the accepting-mode quantum and the Huang-Rhys factor.

Let $C>0$ be the electronic (promoting) coupling, $\omega_M>0$ the frequency of the accepting mode, $S>0$ its Huang-Rhys factor and $\Delta E>0$ the electronic energy gap. Assume the golden-rule rate with the Condon approximation, a single accepting harmonic mode of equal frequency in both states, initial vibrational ground state (zero temperature), and quasicontinuum averaging of the final vibronic levels, so that the Franck-Condon weighted density of states is the continuous interpolation of the Poisson weights:

$$
k(\Delta E)=\frac{2\pi}{\hbar}C^2\,\frac{1}{\hbar\omega_M}\,e^{-S}\frac{S^{x}}{\Gamma(x+1)},\qquad x=\frac{\Delta E}{\hbar\omega_M},
$$

where $\Gamma(\cdot)$ is Euler's Gamma function. Define $\gamma(\Delta E)=\ln\big(\Delta E/(S\hbar\omega_M)\big)-1$.

**Theorem.** (i) As $\Delta E\to\infty$ with $C$, $\omega_M$ and $S$ fixed,

$$
k(\Delta E)=\frac{\sqrt{2\pi}\,C^2e^{-S}}{\hbar\sqrt{\hbar\omega_M\,\Delta E}}\exp\Big(-\gamma(\Delta E)\frac{\Delta E}{\hbar\omega_M}\Big)\Big(1+O\Big(\frac{\hbar\omega_M}{\Delta E}\Big)\Big).
$$

(ii) In the weak-coupling regime $\Delta E>eS\hbar\omega_M$ one has $\gamma(\Delta E)>0$, and $k$ is strictly decreasing on $\Delta E\ge S\hbar\omega_M$. (iii) Hence $-\ln k(\Delta E)=\gamma(\Delta E)\Delta E/(\hbar\omega_M)+O(\ln\Delta E)$: the logarithm of the rate decreases linearly in the gap up to a logarithmic correction in the slope.

## Context

The energy gap law explains why nonradiative decay slows dramatically as the electronic gap increases and why deuteration of high-frequency C-H modes lengthens excited-state lifetimes; it is a central design rule for emitters in photophysics.

## Depends on

None.

## Proof depends on

None.

## Expansion

For displaced oscillators the zero-temperature Franck-Condon factors are the Poisson weights $e^{-S}S^n/n!$, and quasicontinuum averaging over final levels spaced by $\hbar\omega_M$ replaces the comb of lines by the density $(\hbar\omega_M)^{-1}e^{-S}S^x/\Gamma(x+1)$; Englman and Jortner obtain the same leading form by a saddle-point evaluation of the generating-function integral. Part (i) is Stirling's formula $\Gamma(x+1)=\sqrt{2\pi x}\,x^xe^{-x}(1+O(1/x))$ rewritten with $x=\Delta E/(\hbar\omega_M)$. For (ii), $\frac{d}{dx}\ln\big(S^x/\Gamma(x+1)\big)=\ln S-\psi(x+1)$, and $\psi(x+1)>\ln x$ for $x>0$ gives a negative derivative whenever $x\ge S$. Prerequisites are Franck-Condon factors of displaced oscillators, Stirling's asymptotic expansion with error term, monotonicity and lower bounds for the digamma function, and justification of the quasicontinuum (or saddle-point) replacement of the discrete line spectrum.

## Sources

- [R. Englman, J. Jortner, The energy gap law for radiationless transitions in large molecules, Mol. Phys. 18, 145-164 (1970)](https://doi.org/10.1080/00268977000100171)
