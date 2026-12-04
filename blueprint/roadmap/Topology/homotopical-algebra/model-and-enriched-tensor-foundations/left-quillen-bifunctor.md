# Left Quillen bifunctors

For model categories $\mathcal A,\mathcal B,\mathcal M$, a bifunctor $\odot:\mathcal A\times\mathcal B\to\mathcal M$ is left Quillen when it preserves existing colimits separately and, for cofibrations $i:A\to A'$ and $j:B\to B'$, the pushout-product map

$$
(A'\odot B)\amalg_{A\odot B}(A\odot B')\longrightarrow A'\odot B'
$$

is a cofibration, and is a weak equivalence if either $i$ or $j$ is a weak equivalence. This definition uses the selected model classes in the three categories.

## Depends on

- [Ordinary model category](ordinary-model-category.md)

## Sources

- E. Riehl, *Categorical Homotopy Theory*, New Mathematical Monographs 24, Cambridge University Press, 2014 — [published source](https://emilyriehl.github.io/files/cathtpy.pdf), Definition 11.4.1, p. 143.
