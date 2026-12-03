# Borel images and preimages of analytic sets

Let $X$ and $Y$ be Polish spaces and let $f : X \to Y$ be Borel-measurable. If $A \subseteq X$ is [analytic](analytic-set.md), then $f(A)$ is analytic. If $B \subseteq Y$ is analytic, then $f^{-1}(B)$ is analytic.

Mathlib states special cases: images of analytic sets under continuous maps, or maps continuous on the set (`MeasureTheory.AnalyticSet.image_of_continuous`, `MeasureTheory.AnalyticSet.image_of_continuousOn`); images of open sets and of measurable sets under measurable maps (`IsOpen.analyticSet_image`, `MeasurableSet.analyticSet_image`, the latter on the linked page on measurable images); and preimages of analytic sets under continuous maps into a Hausdorff space (`MeasureTheory.AnalyticSet.preimage`). No version for images or preimages of analytic sets under Borel-measurable maps, which is what this page states, was found in the pinned Mathlib scope reviewed.

## Depends on

- [Analytic sets](analytic-set.md)

## Proof depends on

- [Analytic sets as continuous images of Polish spaces](analytic-sets-as-continuous-images-of-polish-spaces.md)
- [Measurable images of measurable sets are analytic](borel-images-of-borel-sets-are-analytic.md)

## Proof

Give $X$, $Y$ and every Polish space below their Borel σ-algebras. A Polish space with its Borel σ-algebra is a standard Borel space, a continuous map is Borel-measurable, compositions of Borel-measurable maps are Borel-measurable, and a subspace of the separable metrizable space $Y$ is second countable.

1. *Images.* Let $A \subseteq X$ be analytic. By the characterization of analytic sets, $A = g(Z)$ for a Polish space $Z$ and a continuous $g : Z \to X$. The map $f \circ g : Z \to Y$ is Borel-measurable, $Z$ is a measurable subset of itself, and $(f \circ g)(Z) \subseteq Y$ is second countable, so $f(A) = (f \circ g)(Z)$ is analytic by the page on measurable images.
2. *Preimages.* Let $B \subseteq Y$ be analytic. By the same characterization, $B = h(Z)$ for a Polish space $Z$ and a continuous $h : Z \to Y$. The product $X \times Z$ is Polish. Let $E = \{(x, z) \in X \times Z : f(x) = h(z)\}$. The map $(x, z) \mapsto (f(x), h(z))$ from $X \times Z$ to $Y \times Y$ is Borel-measurable, because its coordinates are and the Borel σ-algebra of $Y \times Y$ is the product of the Borel σ-algebras, $Y$ being second countable. The diagonal of $Y \times Y$ is closed, $Y$ being Hausdorff, hence Borel, so $E$ is a Borel subset of $X \times Z$. A point $x$ lies in $f^{-1}(B)$ exactly when $f(x) = h(z)$ for some $z \in Z$, so $f^{-1}(B)$ is the image of $E$ under the continuous projection $X \times Z \to X$, whose image lies in the second-countable space $X$. By the page on measurable images, $f^{-1}(B)$ is analytic.

The source proves this through the characterization of analytic sets as projections of Borel sets (Proposition 7.39) and through Suslin schemes (Proposition 7.36); the proof above uses the characterization by continuous images of Polish spaces instead.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Proposition 7.40 and its proof (book pp. 165–166). The source states this for Borel spaces; this page states it for Polish spaces.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, special cases: `MeasureTheory.AnalyticSet.image_of_continuous`, `MeasureTheory.AnalyticSet.image_of_continuousOn`, `IsOpen.analyticSet_image`, `MeasurableSet.analyticSet_image` and `MeasureTheory.AnalyticSet.preimage`, in `Mathlib.MeasureTheory.Constructions.Polish.Basic`.
