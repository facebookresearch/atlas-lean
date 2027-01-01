# Cotype of a Banach space and its dual under the approximation property, as a statement

Let $X$ be a nonzero real Banach space with the approximation property: for every compact $K\subset X$ and $\epsilon>0$ some bounded finite-rank linear operator $S$ has $\|Sx-x\|<\epsilon$ on $K$. This is the statement that $X$ is $K$-convex if and only if both $X$ and its continuous real dual have finite cotype. Specifically, $K$-convexity means a uniform bound on $L^2(\{-1,1\}^n;X)$ operator norms of the first Rademacher projection, $f\mapsto\sum_i\varepsilon_i\mathbb E[\varepsilon_i f(\varepsilon)]$, over all $n$; the cube has uniform probability. Finite cotype of a space $E$ means that there exist real $q\ge2$ and $C\ge0$ such that all finite families $(x_i)$ in $E$ satisfy

$$\left(\sum_i\|x_i\|^q\right)^{1/q}\le C\sqrt{\mathbb E\left\|\sum_i\varepsilon_i x_i\right\|^2}.$$

The exponents and constants of $X$ and its dual need not agree.

Pisier (1981, §5) asked, as "Problème 5.2", whether a Banach space $X$ such that $X$ and its dual both have finite cotype must have nontrivial type ("Est-il vrai que p(X) > 1 ?"); by his theorem in the same exposé, nontrivial type is equivalent to $K$-convexity. A proof for spaces with the approximation property has been claimed in an OpenAI preprint, "The cotype–cotype conjecture under the approximation property" (23 September 2026).

## Depends on


- [Approximation property](has-approximation-property.md).
- [First Rademacher projection](first-rademacher-projection.md)
- [K-convexity of a Banach space](k-convexity.md)
- [Rademacher cotype of a Banach space](../rademacher-type-and-cotype/has-cotype.md)

## Expansion

- Record exact locators in the formal challenge and the OpenAI preprint for the definitions used in the statement. Reuse the approximation-property and Rademacher cotype pages, and relate the finite-cube formulation to the linked projection and K-convexity definitions on the infinite product.
- For the classical forward implication, supply the implication from K-convexity to nontrivial type and the dual-space argument needed to obtain finite cotype of both spaces.
- Add pages for the intermediate results of the preprint’s proof under the approximation property, with exact preprint locators and corresponding formal-development locators.

## Proof depends on

- [Rademacher type of a Banach space](../rademacher-type-and-cotype/has-type.md)
- [Type–cotype duality for a K-convex Banach space](k-convex-type-cotype-duality.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Cotype.mainTarget_proved` in the challenge file [lean/ComparatorChallenges/Cotype.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Cotype.lean#L47-L54), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Cotype.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- G. Pisier, *Semi-groupes holomorphes et K-convexité*, Séminaire d'Analyse Fonctionnelle (École Polytechnique) 1980–1981, Exposé 2, <https://www.numdam.org/item/SAF_1980-1981____A2_0.pdf>: §5, Problème 5.2.
- OpenAI, *The cotype–cotype conjecture under the approximation property* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-cotype-cotype-conjecture-under-the-approximation-property-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
