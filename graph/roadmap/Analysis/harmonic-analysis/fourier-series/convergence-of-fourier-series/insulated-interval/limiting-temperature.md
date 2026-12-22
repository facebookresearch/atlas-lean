# Limiting temperature on an insulated interval

Let a wire of length $L>0$ and constant diffusivity $\kappa>0$ be insulated along its length and at both ends. Let $f:[0,L]\to\mathbb R$ have cosine coefficients as in the definition of $U_f$, with its cosine series representing $f$ at every interior point. For the corresponding cosine-series solution $u$ and each fixed $x\in[0,L]$,

$$
\lim_{t\to\infty}u(x,t)=\frac1L\int_0^L f(s)\,ds.
$$

## Depends on

- [Heat problem on an interval with insulated ends](insulated-interval-heat-problem.md)
- [Cosine-series temperature field on an interval](cosine-series-temperature-field.md)
- [Cosine coefficient of a cable profile](../../../../../Biology/mathematical-neuroscience/membranes-excitability-and-single-neurons/time-dependent-passive-cable-equation/mode-coeff.md): at frequency zero the unnormalized coefficient is the integral of the profile.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Cosine-series solution of the insulated heat problem](cosine-series-solution.md)
- [Decaying exponential tends to zero](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): each positive-frequency term decays.

## Expansion

Justify taking the large-time limit in the full series, beyond termwise decay, in Lebl, §4.6.3, p. 240.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.6.3, p. 239 (cosine-series solution) and p. 240, final two paragraphs (the surviving constant is the initial mean at every position).
