# Involutive distributions are cut out by forms

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Let $\omega_1,\ldots,\omega_q$ be a maximal-rank Pfaff system, meaning that
its chartwise conormal map is locally split-surjective with a free kernel
and an adapted decomposition $V\cong U\oplus R^q$. Its common-zero
pre-distribution is involutive if and only if, at every $x$,
$$(d\omega_i)_x=\sum_j(\omega_j)_x\wedge\alpha_{ij,x}$$
for suitable one-cotangents $\alpha_{ij,x}$.
The wedge uses Kock's simplicial cup convention. In converting the
adapted alternating-bilinear lemma to that convention the multiplier
cotangents are rescaled by $2$. No global multiplier forms are asserted.
The implication from ideal membership to involutivity needs no maximal-rank
condition; the converse uses the stated adapted conormal hypothesis.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Adapted maximal-rank Pfaff systems](definitions/maximal-rank-pfaff-system.md) — `af_46ab20b7ee36d8668d1591b0`
- [Pre-distributions on a neighbour graph](definitions/pre-distribution.md) — `af_f34d4d7e50b1997b5566b30d`
- [Involutive pre-distributions](definitions/involutive-pre-distribution.md) — `af_b4b723ddf37173d9ae19df08`
- [Classical cotangents and the cotangent bundle](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/cotangent-bundle.md) — `af_b3bb2373b5bb78e72edbdbd7`
- [Combinatorial cotangents](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/combinatorial-cotangent.md) — `af_b1e630904a6b87579a54ab21`
- [Simplicial two-cotangents at a point](definitions/two-cotangent.md) — `af_f1f4de692b03757885333a56`
- [The simplicial coboundary of cochains](../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/coboundary-of-a-form.md) — `af_5c1f4937f0c2143491a53f03`
- [The cup product of combinatorial forms](../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/wedge-of-combinatorial-forms.md) — `af_c83ce6ca2bb1a4c760088866`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Combinatorial and classical cotangents correspond](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/cotangents-correspond.md) — `af_adfd6d5653939329dd2f8acf`
- [Two-cotangents have unique alternating bilinear chart extensions](supporting-results/two-cotangent-extension.md) — `af_23bc6b141e544f6e43664feb`
- [The adapted-coordinate alternating two-form ideal lemma](supporting-results/adapted-alternating-two-form-ideal.md) — `af_ff064d49c7bb7026ec31cf98`
- [Mutual infinitesimal neighbours determine an alternating bilinear map](supporting-results/alternating-bilinear-model-determination.md) — `af_226bf009905ab77bc4162fad`
- [The cup product of simplicial forms is a form](../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/cup-product-of-forms-is-a-form.md) — `af_23035e898da036d9f968a7f5`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §3.6, Proposition 3.6.1 and Theorem 3.6.2; §9.9, Proposition 9.9.1.
  [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009
  author draft; numbering to verify against print.
