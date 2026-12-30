# Monotonicity and neutral slope of the fixation factor

For real scaled selection $S$, let $F(S)=K_{S/2}$ be the multiplier in the
[weak-selection rate](weak-selection-rate.md), with $K$ the slope constant
of Kimura's fixation function. Thus $F(0)=1$ and
$F(S)=S/(1-e^{-S})$ for $S\ne 0$.

As a function of **selection**, $F$ is continuously differentiable and
strictly increasing on $\mathbb R$, with $F'(S)>0$ everywhere and
$F'(0)=1/2$. For deleterious effects $F(-y)=y/(e^y-1)$ for every $y>0$.
At the other extreme the [large positive selection asymptotic](../../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/kimura-slope-is-equivalent-two-mul.md)
is $F(S)/S\to 1$ as $S\to+\infty$.

## Depends on

- [Slope constant of Kimura's fixation function](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope.md)

## Proof depends on

- [Continuous differentiability of the extension of $x/(e^x-1)$](../../mathematical-neuroscience/hodgkin-huxley-model/cont-diff-vtrap.md)
- [Derivative of that extension at zero](../../mathematical-neuroscience/hodgkin-huxley-model/deriv-vtrap-zero.md)
- [Derivative away from zero](../../mathematical-neuroscience/hodgkin-huxley-model/has-deriv-at-vtrap.md)
- [Large positive selection asymptotic of the slope constant](../../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/kimura-slope-is-equivalent-two-mul.md)

## Sources

- ATLAS, `Domains.Biology.PopulationGenetics.Diffusion.WrightFisher`, `kimuraSlope`, for the definition of $K$. The response to selection in the variable $S$, including strict increase and the derivative at neutrality, is derived here.
