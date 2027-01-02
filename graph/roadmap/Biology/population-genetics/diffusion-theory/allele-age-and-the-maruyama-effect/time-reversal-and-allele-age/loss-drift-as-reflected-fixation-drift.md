# The drift conditioned on loss is the reflected drift conditioned on fixation

Let $\sigma$ be real, let $u_\sigma$ be [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md), and let $b^{\mathrm{loss}}_\sigma$ be the drift of the diffusion conditioned on loss and $b^{\mathrm{fix}}_{-\sigma}$ that of the [diffusion conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/conditioned-on-fixation-martingale-problem.md) with coefficient $-\sigma$:

$$
b^{\mathrm{loss}}_\sigma(y)=\sigma y(1-y)-y(1-y)\frac{u_\sigma'(y)}{1-u_\sigma(y)}\quad(0\le y<1),\qquad b^{\mathrm{loss}}_\sigma(1)=-1,
$$

where $1-u_\sigma(y)>0$ for $0\le y<1$, and

$$
b^{\mathrm{fix}}_{-\sigma}(x)=-\sigma x(1-x)+x(1-x)\frac{u_{-\sigma}'(x)}{u_{-\sigma}(x)}\quad(0<x\le1),\qquad b^{\mathrm{fix}}_{-\sigma}(0)=1,
$$

where $u_{-\sigma}(x)>0$ for $0<x\le1$.

Then for every $y\in[0,1]$

$$
b^{\mathrm{loss}}_\sigma(y)=-\,b^{\mathrm{fix}}_{-\sigma}(1-y).
$$

So $b^{\mathrm{loss}}_\sigma$ is continuous on $[0,1]$, and for every twice differentiable $f$ and $g(z)=f(1-z)$ the generators $L^{\mathrm{loss}}_\sigma f(y)=\frac12y(1-y)f''(y)+b^{\mathrm{loss}}_\sigma(y)f'(y)$ and $L^{\mathrm{fix}}_{-\sigma}g(x)=\frac12x(1-x)g''(x)+b^{\mathrm{fix}}_{-\sigma}(x)g'(x)$ satisfy

$$
L^{\mathrm{loss}}_\sigma f(y)=L^{\mathrm{fix}}_{-\sigma}g(1-y)\qquad(0\le y\le1).
$$

## Depends on

- [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Kimura's fixation probability is strictly increasing](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/strict-mono-kimura-fixation.md), [vanishes at frequency zero](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-zero-right.md) and [equals one at frequency one](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-one-right.md), for the two denominators
- [Reflecting the frequency negates σ in the Wright–Fisher generator](../../fixation-and-absorption-in-the-wright-fisher-dif/generator-neg-one-sub.md), for the derivatives of the reflected test function
- [Allele-relabeling symmetry of Kimura's fixation probability](../../selection-and-dominance-in-kimura-s-fixation-pro/kimura-fixation-neg.md), for $u_{-\sigma}(1-y)=1-u_\sigma(y)$
- [Derivative of Kimura's fixation probability at a point](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/has-deriv-at-kimura-fixation.md), with the chain rule, for $u_{-\sigma}'(1-y)=u_\sigma'(y)$
- [Doob h-transform: the Wright–Fisher diffusion conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/conditioned-on-fixation-martingale-problem.md), for the continuity of $b^{\mathrm{fix}}_{-\sigma}$ on $[0,1]$

## Expansion

- Compare the drift at interior frequencies $0<y<1$ with the drift that conditioning adds in Durrett's (7.52), p. 288. The value $b^{\mathrm{loss}}_\sigma(1)=-1$ and the continuity at $1$, an extension to the endpoint, are derived here and not taken from the source.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, Section 7.9, p. 287, for conditioning on fixation or on loss, as background. The identity and its proof are derived here.
