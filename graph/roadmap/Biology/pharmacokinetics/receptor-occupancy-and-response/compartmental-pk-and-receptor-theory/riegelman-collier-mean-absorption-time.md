# Riegelman-Collier additivity of mean absorption and dissolution times

Because the plasma curve after an oral dose is the input rate convolved with the disposition impulse response, normalized first moments add: $\mathrm{MRT}_{\mathrm{oral}}=\mathrm{MRT}_{\mathrm{iv}}+\mathrm{MAT}$, so mean absorption and dissolution times are differences of plasma moments.

Let disposition be linear and time invariant with plasma impulse response $h\ge0$, let an extravascular dose enter at rate $r\ge0$, so that $C=r*h$, and for a nonnegative integrable $g$ with $0<\int g$ and $\int tg<\infty$ put $\mathrm M(g)=\int tg/\int g$. Assume $h$ and $r$ have positive areas and finite first moments.

**Theorem (Riegelman and Collier, 1980).** Under the hypotheses above

$$
\mathrm{MRT}_{\mathrm{ev}}=\mathrm M(r*h)=\mathrm M(h)+\mathrm M(r)=\mathrm{MRT}_{\mathrm{iv}}+\mathrm{MAT}.
$$

If moreover $r=d*a$, where $d$ is the in vivo dissolution rate and $a$ the absorption kernel of dissolved drug, both with positive areas and finite first moments, then $\mathrm{MAT}=\mathrm{MDT}+\mathrm{MAT}_{\mathrm{sol}}$ with $\mathrm{MDT}=\mathrm M(d)$ and $\mathrm{MAT}_{\mathrm{sol}}=\mathrm M(a)$.

## Depends on

None.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Convolution representation of the plasma curve after extravascular dosing as input rate convolved with the disposition impulse response
2. Additivity of normalized first moments under convolution, by interchange of integrals
3. Mean absorption time as a moment difference and, under a further convolution assumption, the split into dissolution and solution-absorption times

## Sources

- [S. Riegelman and P. Collier, *The application of statistical moment theory to the evaluation of in vivo dissolution time and absorption time*, J. Pharmacokinet. Biopharm. 8 (1980), 509-534](https://doi.org/10.1007/BF01059549)
