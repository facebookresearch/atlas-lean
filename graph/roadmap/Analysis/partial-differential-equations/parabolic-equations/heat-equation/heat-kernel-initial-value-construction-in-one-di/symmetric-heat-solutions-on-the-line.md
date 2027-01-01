# Heat solutions on the line with odd or even data

Let $k>0$ and, for $t>0$, $G_t(v)=e^{-v^2/(4kt)}/\sqrt{4\pi kt}$, the [Gaussian of diffusivity $k$](../fick-diffusion/gauss.md), so that $\int_{\mathbb R}G_t=1$. Let $H:\mathbb R\to\mathbb R$ be bounded and continuous, let $w(x,t)=\int_{\mathbb R}G_t(x-y)H(y)\,dy$ for $x\in\mathbb R$ and $t>0$, and let $a\in\mathbb R$.

1. If $H(2a-z)=-H(z)$ for all $z$, then $w(a,t)=0$ for all $t>0$.
2. If $H(2a-z)=H(z)$ for all $z$, then $\partial_xw(a,t)=0$ for all $t>0$.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md)

## Proof depends on

- [The time-scaled heat solution is smooth at positive times](../joint-positive-time-smoothness-of-heat-evolution/heat-solution-cont-diff-on-scaled.md), for the existence of $\partial_xw$
- [Translation invariance of Lebesgue measure](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md), for the substitution $y=2a-z$
- Lebesgue measure on the line is invariant under $y\mapsto-y$ (`MeasureTheory.Measure.measurePreserving_neg` with `volume` in Mathlib), for the same substitution

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
