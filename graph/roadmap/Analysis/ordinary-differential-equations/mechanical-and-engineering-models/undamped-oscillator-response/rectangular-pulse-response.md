# Response of the unit-frequency oscillator to a rectangular pulse

Let $x$ be the displacement of an undamped oscillator of natural angular frequency $1$, with $x(0)=x'(0)=0$. Apply a unit input from $t=1$ up to, but not including, $t=5$: the equation is $x''+x=\mathbf{1}_{[1,5)}$ for $t\geq 0$, read away from the two switching times with $x$ and $x'$ continuous across each switch. The displacement is

$$
x(t)=\mathbf{1}_{[1,\infty)}(t)\bigl(1-\cos(t-1)\bigr)
    -\mathbf{1}_{[5,\infty)}(t)\bigl(1-\cos(t-5)\bigr),
$$

where $\mathbf{1}_S$ denotes the indicator of $S$.

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/mass-spring-damper.md)
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Initial position and velocity on the one-dimensional line](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/initial-conditions.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md)

## Expansion

- Prove that for $a\geq 0$ the Laplace transform of the delayed unit step $\mathbf{1}_{[a,\infty)}$ is $e^{-as}/s$ for $s>0$ (Lebl, 2026, §6.1.1, Example 6.1.4, pp. 294–295).
- Prove that the Laplace transform is linear: if $f$ and $g$ have Laplace transforms at $s$ and $A,B$ are constants, then $\mathcal L\{Af+Bg\}(s)=A\,\mathcal L\{f\}(s)+B\,\mathcal L\{g\}(s)$ (stated without proof in Lebl, 2026, §6.1.1, Theorem 6.1.1, p. 295).
- Prove that if $g$ is continuous on $[0,\infty)$ with $g'$ continuous and $g''$ piecewise continuous, and $g$ and $g'$ are of exponential order, then $\mathcal L\{g''\}(s)=s^2\mathcal L\{g\}(s)-s\,g(0)-g'(0)$ for all sufficiently large $s$ (stated without proof in Lebl, 2026, §6.2.1, Table 6.2 and the preceding paragraph, p. 300).
- Prove that for $a\geq 0$ and $f$ of exponential order on $[0,\infty)$, the function $t\mapsto f(t-a)\mathbf{1}_{[a,\infty)}(t)$ has Laplace transform $e^{-as}\mathcal L\{f\}(s)$ for all sufficiently large $s$ (stated without proof in Lebl, 2026, §6.2.3, (6.1), p. 302).
- Prove that the Laplace transform of $1-\cos t$ is $\dfrac{1}{s(s^2+1)}$ for $s>0$ (stated without proof in Lebl, 2026, §6.2.3, Example 6.2.2, p. 303).
- Prove that if $f$ and $g$ are continuous functions of exponential order on $[0,\infty)$ and $\mathcal L\{f\}(s)=\mathcal L\{g\}(s)$ for all $s$ greater than some constant, then $f(t)=g(t)$ for all $t\geq 0$ (stated without proof in Lebl, 2026, §6.1.2, Theorem 6.1.3, p. 297).
- Prove that the inverse Laplace transform is linear on continuous functions of exponential order: if $\mathcal L\{f\}=F$ and $\mathcal L\{g\}=G$ for such $f,g$ and $A,B$ are constants, then $\mathcal L^{-1}\{AF+BG\}=A\,\mathcal L^{-1}\{F\}+B\,\mathcal L^{-1}\{G\}$ (stated without proof in Lebl, 2026, §6.1.3, p. 297).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11 (18 May 2026), §6.2.3, Example 6.2.2, pp. 302–303: the book gives the response for the input on $[1,5)$ using the time-shift rule (6.1), p. 302; verification of the unshifted transform pair for $1-\cos t$ is left to the reader, p. 303. The matching of $x,x'$ at the switches is read from the displayed response; see also §6.2.1, p. 300, for the continuous, piecewise-smooth transform rule.
