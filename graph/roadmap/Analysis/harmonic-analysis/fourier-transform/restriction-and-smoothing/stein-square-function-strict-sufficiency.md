# Strict sufficiency conjecture for Stein's radius square function

Let $d\ge 2$ be an integer and $2<p<\infty$ a real exponent. For Stein's square function $\mathcal G^\alpha$ of the Bochner–Riesz radius derivative, the conjecture is that the strict condition

$$
\alpha>\max\left\{\frac12,\ d\left(\frac12-\frac1p\right)\right\}
$$

on the real order $\alpha$ suffices for the following bound. There is a finite $C=C(d,p,\alpha)>0$ such that, for every complex Schwartz function $f$ on $\mathbb R^d$,

$$
\|\mathcal G^\alpha f\|_{L^p(\mathbb R^d)}\le C\|f\|_{L^p(\mathbb R^d)}.
$$

Both spatial norms use Lebesgue measure. The square function takes the $L^2$ norm in the radius $t>0$ with measure $t\,dt$ before the spatial norm is taken.

## Depends on

- [Stein's square function of the radius derivative](stein-radius-square-function.md)
- [Extended norm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-seminorms-and-their-comparison/the-extended-lp-seminorm-of-a-function.md)

## Proof depends on

- [Radius derivative multiplier](bochner-riesz-radius-derivative.md) for the formulation with the $L^2(dt/t)$ norm of the multiplier output

## Expansion

Separate the planar estimate from the higher-dimensional one. For $d\ge 3$, distinguish $2<p<2(d+2)/d$ from $p\ge 2(d+2)/d$, keeping the lower endpoint in the second range. Each part needs a bound uniform in $f$ over the full radius integral. The [necessary order](stein-square-function-necessary-order.md) concerns the converse, not a hypothesis for this direction.

## Remarks

The source's claims beyond the statement above. The following reports use the numbering of Lee's arXiv version, §1 around (4) (not read; unverified). That version is a preprint; these reports are not proof prerequisites.

- For $1<p\le 2$, Lee reports the criterion $\alpha>d(1/p-1/2)+1/2$ for boundedness, in both directions (not read; unverified).
- For $p>2$, Lee credits the planar case to Carbery, §1, reference [14] (not read; unverified).
- In dimensions $d\ge 3$, Lee credits the range $p>2(d+1)/(d-1)$ to Christ and Seeger, §1, references [20] and [44] (not read; unverified), and reports the range $p\ge 2(d+2)/d$ with Rogers and Seeger, §1, reference [34] (not read; unverified).

The OpenAI manuscript's abstract reports sharp estimates for Stein's square function (not read; unverified). It is an unrefereed preprint.

## Sources

- Conjecture and reports: Sanghyuk Lee, [*Square function estimates for the Bochner-Riesz means*](https://arxiv.org/abs/1708.01084v3), arXiv:1708.01084v3 (2018), §1, discussion of (4) (not read; unverified).
- Journal citation: Sanghyuk Lee, [*Square function estimates for the Bochner–Riesz means*](https://doi.org/10.2140/apde.2018.11.1535), Analysis & PDE **11** (2018), no. 6, pp. 1535–1586 (not read; unverified). The equation and reference numbers above refer only to the arXiv version.
- OpenAI, *Local smoothing for the Euclidean wave equation*, manuscript dated 25 October 2026, abstract (not read; unverified).
