# Left Quillen bifunctors

Let $\mathcal A$, $\mathcal B$ and $\mathcal C$ be model categories complete and cocomplete in a fixed small-diagram universe $w$. A bifunctor $\odot:\mathcal A\times\mathcal B\to\mathcal C$ is left Quillen if it preserves $w$-small colimits separately in each variable and, for every pair of cofibrations $i:A\to A'$ and $j:B\to B'$, the canonical pushout-product map

$$
i\mathbin{\square}j:(A'\odot B)\amalg_{A\odot B}(A\odot B')\longrightarrow A'\odot B'
$$

is a cofibration, and is a trivial cofibration if either $i$ or $j$ is trivial. Trivial here means also a weak equivalence in the selected model structure.

## Depends on

- [Ordinary model category](ordinary-model-category.md)
- [Complete and cocomplete category context](complete-and-cocomplete-category-context.md)

## Sources

- E. Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, Construction 11.1.7, pp. 135–136, and Definitions 11.3.1 and 11.4.1, pp. 138 and 143.
