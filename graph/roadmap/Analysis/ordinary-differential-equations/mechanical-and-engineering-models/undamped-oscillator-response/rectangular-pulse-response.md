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

Attach the transform of a delayed unit step (Lebl, Example 6.1.4, pp. 294–295), forward linearity (Theorem 6.1.1, p. 295), the second-derivative rule for continuous velocity with piecewise continuous derivative (§6.2.1, Table 6.2 and preceding paragraph, p. 300), the time-shift rule (6.1), p. 302, the transform pair for $1-\cos t$ (Example 6.2.2, p. 303), and uniqueness and linearity for inversion (§§6.1.2–6.1.3, p. 297).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11 (18 May 2026), §6.2.3, Example 6.2.2, pp. 302–303: the book gives the response for the input on $[1,5)$ using the time-shift rule (6.1), p. 302; verification of the unshifted transform pair for $1-\cos t$ is left to the reader, p. 303. The matching of $x,x'$ at the switches is read from the displayed response; see also §6.2.1, p. 300, for the continuous, piecewise-smooth transform rule.
