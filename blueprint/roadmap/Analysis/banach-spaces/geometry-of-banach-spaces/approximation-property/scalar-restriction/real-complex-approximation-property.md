---
declaration: theorem
---

# Real and complex approximation properties agree

For a complex normed space $E$, complex AP holds if and only if its underlying real normed space has real AP.

## Proof sketch

A complex finite-rank map has finite real rank: a finite complex generating family and its multiples by $i$ span the range over $\mathbb R$. Conversely approximate the compact set $K\cup iK$ by a real finite-rank $S$, and apply the projection $S_{\mathbb C}=(S-JSJ)/2$. Its range lies in the complex span of a finite real generating family for $\operatorname{range}(S)$. For $x\in K$, its error is at most the average of the errors at $x$ and $ix$, so the same tolerance gives complex AP. The topology and norm are unchanged under scalar restriction.

## Depends on

- [Approximation property](../has-approximation-property.md)
- [Normed vector space](../../../normed-spaces/normed-space.md)

## Proof depends on

- [Projection onto complex-linear bounded operators](../szankowski-counterexample/approximation-counterexample/real-operator-complex-linearity-projection.md)

## Sources

- Atlas-Lean, the approximation-property construction at public revision 370dcec1542d7ab3dbc2b980e944feded2154876 — [source edition](https://github.com/facebookresearch/atlas-lean/blob/370dcec1542d7ab3dbc2b980e944feded2154876/MathlibExt/Analysis/FunctionalAnalysis/ApproximationProperty.lean), HasApproximationProperty definition, lines69–73; explicit finite-rank scalar-averaging argument in this article.
