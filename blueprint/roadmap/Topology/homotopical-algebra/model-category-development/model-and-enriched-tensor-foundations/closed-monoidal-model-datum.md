# The closed symmetric monoidal model datum

Let $\mathcal V$ be a closed symmetric monoidal category with tensor $\otimes$, unit $\mathbf1$, internal Hom $[-,-]$, and a model structure. Assume $\mathcal V$ is complete and cocomplete in the fixed small-diagram universe $w$. It is a closed symmetric monoidal model category if the two-variable adjunction supplied by $\otimes$ and the two internal-Hom adjoints (using symmetry) is Quillen. For this adjunction it is equivalent to require that $\otimes$ be a left Quillen bifunctor.

The unit condition additionally requires a cofibrant replacement $q:Q\mathbf1\to\mathbf1$ (a trivial fibration with cofibrant source) such that for each cofibrant $v$ both composites

$$
Q\mathbf1\otimes v\xrightarrow{q\otimes1_v}\mathbf1\otimes v\cong v,
\qquad
v\otimes Q\mathbf1\xrightarrow{1_v\otimes q}v\otimes\mathbf1\cong v
$$

are weak equivalences. The ordinary tensor unit need not be cofibrant.

## Depends on

- [Ordinary model category](ordinary-model-category.md)
- [Complete and cocomplete category context](complete-and-cocomplete-category-context.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)
- [Left Quillen bifunctors](left-quillen-bifunctor.md)
- [Quillen two-variable adjunctions](quillen-two-variable-adjunction.md)
- [Closed symmetric monoidal model axioms](../../closed-symmetric-monoidal-model-source-axioms/is-closed-symmetric-monoidal-model-categ.md)
- [Unit replacement witness](../../closed-symmetric-monoidal-model-source-axioms/monoidal-unit-axiom-witness.md)

## Sources

- E. Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, Definition 11.3.1, p. 138; Lemma 11.4.3, p. 143; Definition 11.4.6, p. 144.
