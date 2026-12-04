# Left Quillen bifunctors

For complete and cocomplete model categories $\mathcal A,\mathcal B,\mathcal M$ in a fixed small-diagram universe $w$, a bifunctor $\odot:\mathcal A\times\mathcal B\to\mathcal M$ is left Quillen when it preserves existing colimits separately and, for cofibrations $i:A\to A'$ and $j:B\to B'$, the pushout-product map

$$
(A'\odot B)\amalg_{A\odot B}(A\odot B')\longrightarrow A'\odot B'
$$

is a cofibration, and is a weak equivalence if either $i$ or $j$ is a weak equivalence. This definition uses the selected model classes in the three categories.

The chosen cofibrations, fibrations and weak equivalences satisfy the model axioms. Completeness and cocompleteness here mean limits and colimits for every diagram indexed by a $w$-small ordinary category; these are additional hypotheses on the underlying categories. The finite-limit and finite-colimit fields of the native model datum do not provide them. All colimit-preservation assertions refer to that same diagram universe.

## Depends on

- [Ordinary model category](ordinary-model-category.md)
- [Complete and cocomplete category context](complete-and-cocomplete-category-context.md)

## Sources

- E. Riehl, *Categorical Homotopy Theory*, New Mathematical Monographs 24, Cambridge University Press, 2014 — [published source](https://emilyriehl.github.io/files/cathtpy.pdf), Definition 11.4.1, p. 143; Definition 11.3.1, p. 138.
