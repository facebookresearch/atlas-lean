# Periodic response of an undamped oscillator to an on-off force

Let $F$ have period $2$, with $F(t)=0$ on $(-1,0)$ and $F(t)=1$ on $(0,1)$. For the undamped oscillator $x''+2x=F(t)$, the particular displacement with the period of the input and no free oscillation is

$$
 x_{\mathrm{per}}(t)=\frac14+
 \sum_{\substack{n\ge1\\ n\ \mathrm{odd}}}
 \frac{2\sin(n\pi t)}{\pi n(2-n^2\pi^2)}.
$$

The input has mean $1/2$ and only odd sine harmonics besides its mean. The constant term of the displacement is $1/4$, and none of those harmonics has the natural frequency $\sqrt{2}$. Here periodic response means a particular solution, not a claim that free oscillations decay. The force and the differential equation are read between switching times; values assigned to the force at integers do not affect its Fourier coefficients.

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/mass-spring-damper.md): the displacement is scalar and the damping coefficient is zero.
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Symmetric Fourier partial sums](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-partial-sum.md)
- [Convergence of a series in order](../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md): on each open half-period the Fourier series of the input gives its constant value. Integration over the on half gives the odd sine coefficients $2/(n\pi)$.
- [For D ≠ 0, the particular response solves the forced equation](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/particular-response-solves.md): in the undamped case a sine mode, like its phase-shifted cosine, is multiplied by $2-n^2\pi^2$ under the oscillator operator. Matching its coefficient gives the displayed denominator.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§4.5.1, Example 4.5.1, p. 227](https://www.jirka.org/diffyqs/diffyqs.pdf#page=227) (on-off forcing and its coefficients); [p. 228](https://www.jirka.org/diffyqs/diffyqs.pdf#page=228) (periodic response).
