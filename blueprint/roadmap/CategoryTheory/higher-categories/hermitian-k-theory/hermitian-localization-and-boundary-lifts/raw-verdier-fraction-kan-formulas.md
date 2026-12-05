# Kan extension by raw Verdier fractions

Let $p\colon\mathcal D\to\mathcal E$ be a raw Verdier projection of small
stable ∞-categories and write $\mathcal K=\ker p$. For $y\in\mathcal D$, let
$\mathcal K_{/y}$ be the ∞-category of arrows $k\to y$ with $k\in\mathcal K$,
and let $\mathcal K_{y/}$ use arrows $y\to k$ instead. If $\mathcal A$ is a
stable ∞-category with filtered colimits, then for $F\colon\mathcal D\to\mathcal A$
and $G\colon\mathcal D^{\mathrm{op}}\to\mathcal A$ there are natural pointwise
formulas

$$
(\operatorname{Lan}_p F)(py)\simeq
 \operatorname*{colim}_{(k\to y)\in\mathcal K_{/y}} F(\operatorname{cof}(k\to y)),
\qquad
(\operatorname{Lan}_{p^{\mathrm{op}}}G)(py)\simeq
 \operatorname*{colim}_{(y\to k)\in(\mathcal K_{y/})^{\mathrm{op}}}
 G(\operatorname{fib}(y\to k)).
$$

In particular the second formula applies to a reduced quadratic
$\Phi\colon\mathcal D^{\mathrm{op}}\to\mathrm{Sp}$. Neither input functor
needs to be exact for the pointwise computation.

## Proof sketch

For $k\to y$ the quotient of its cofiber identifies with $py$ by the
inverse of the quotient of $y\to\operatorname{cof}(k\to y)$. These are the
arrows in the slice used in the pointwise left Kan extension. For a test
arrow $px\to py$ in the quotient, the space of factorizations through the
cofiber diagram is the fiber of the filtered-colimit formula for quotient
mapping spaces. That formula is obtained from the mapping-spectrum
formula by applying $\Omega^\infty$, and the fiber is contractible. Thus
the cofiber diagram is cofinal in the slice. Passage to opposite stable
categories gives the fiber diagram and the second formula.

## Depends on

- [Strict Verdier sequences of small stable categories](../../algebraic-k-theory/stable-categorical-k-theory/categorical-k-invariants/strict-verdier-sequence.md)
- [Pointwise left Kan extension](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)

## Proof depends on

- [Stable Verdier Quotient](../../../../Topology/not-yet-classified/bgtverdier-quotients/stable-verdier-quotient.md)
- [Cofinal functor of infinity-categories](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/cofinal-functor.md)
- [Filtered continuity of the infinite-loop-space functor](../stable-completions/omega-infinity-filtered-colimits.md)

## Expansion

1. Construct the filtered fraction categories and their cofinal maps to the actual Kan-extension slices at raw quotient scope; the universal property of the quotient alone does not give the cofinality witnesses.

## Sources

- Calmès et al., *Hermitian K-theory for stable ∞-categories II: Cobordism categories and additivity*, Acta Mathematica 235 (2025), 149–400, [DOI 10.4310/acta.2025.n235.n2.a1](https://doi.org/10.4310/acta.2025.n235.n2.a1). Numbered results and pages refer to the [author edition v5](https://arxiv.org/abs/2009.07224v5). Remark 1.1.7 (pp. 17–18), Proposition A.1.5 and Remark A.1.6 (pp. 117–118).
