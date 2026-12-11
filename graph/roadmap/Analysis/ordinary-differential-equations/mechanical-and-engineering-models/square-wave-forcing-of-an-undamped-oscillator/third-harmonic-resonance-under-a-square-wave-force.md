# Third-harmonic resonance under a square-wave force

Let $F$ have period $2$, with $F(t)=-1$ on $(-1,0)$ and $F(t)=1$ on $(0,1)$. For the undamped oscillator

$$
 2x''(t)+18\pi^2x(t)=F(t),
$$

one particular displacement is

$$
 x_p(t)=-\frac{t\cos(3\pi t)}{9\pi^2}
 +\sum_{\substack{n\ge1,\ n\ \mathrm{odd}\\ n\ne3}}
 \frac{2\sin(n\pi t)}{\pi^3 n(9-n^2)}.
$$

The natural angular frequency is $3\pi$. The third sine harmonic of the force therefore produces the time-multiplied cosine rather than another periodic sine term. All the other odd harmonics contribute to the periodic series. With no initial values prescribed, the complementary terms $A\cos(3\pi t)+B\sin(3\pi t)$ may be added, where $A,B$ are real constants. The equation is asserted off the integer switching times.

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/mass-spring-damper.md): the displacement is scalar and the damping coefficient is zero.
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Symmetric Fourier partial sums](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-partial-sum.md)
- [Convergence of a series in order](../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md): the square wave is represented away from its jumps by the odd sine coefficients $4/(n\pi)$.
- [For D ≠ 0, the particular response solves the forced equation](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/particular-response-solves.md): for $n\ne3$ the oscillator multiplies $\sin(n\pi t)$ by $2\pi^2(9-n^2)$.
- [The secular response solves m x″ + m ω₀² x = F cos(ω₀ t) for m, ω₀ > 0](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/resonant-response-solves.md): for the sine phase the time-weighted mode is a cosine. Substituting $t\cos(3\pi t)$ gives $-12\pi\sin(3\pi t)$; its coefficient must match the forcing coefficient $4/(3\pi)$.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§4.5.2, Example 4.5.2, p. 229](https://www.jirka.org/diffyqs/diffyqs.pdf#page=229) (equation (4.10) and the driving series), [p. 230](https://www.jirka.org/diffyqs/diffyqs.pdf#page=230) (complementary solution and coefficient calculation), [p. 231](https://www.jirka.org/diffyqs/diffyqs.pdf#page=231) (particular solution). Exercise 4.5.1 asks to verify the **input** series; the resonant and nonresonant response coefficients are worked in the text.
