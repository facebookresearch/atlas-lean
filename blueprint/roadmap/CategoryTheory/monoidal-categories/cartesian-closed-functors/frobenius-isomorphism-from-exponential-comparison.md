# An invertible exponential comparison makes the Frobenius morphism invertible

Let $\mathcal C,\mathcal D$ be categories in the same hom-universe with chosen cartesian
monoidal structures and closed structures for the left tensor functors. Let
$F:\mathcal C\to\mathcal D$ preserve binary products, let $h:L\dashv F$, and fix
$A\in\mathcal C$.

If the natural exponential comparison $\chi_A:F(B^A)\to(FB)^{FA}$ is an isomorphism,
then the Frobenius natural transformation is an isomorphism. In components, for every
$B\in\mathcal D$ the canonical composite

$$
L(FA\times B)\longrightarrow LFA\times LB\xrightarrow{\epsilon_A\times1}A\times LB
$$

is invertible, where $\epsilon$ is the counit of $h$. The hypothesis concerns the whole
comparison transformation at this fixed $A$, not just one of its components. Neither
full faithfulness of $F$ nor binary-product preservation by $L$ is assumed.

## Sources

- Mathlib, [`CategoryTheory.frobeniusMorphism_iso_of_expComparison_iso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Functor.lean#L162 "CategoryTheory.frobeniusMorphism_iso_of_expComparison_iso"),
  `Mathlib.CategoryTheory.Monoidal.Closed.Functor`.
- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  the forward implication of Lemma 2.6(i), with the product factors interchanged.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
