# An enriched model tensor-cotensor-Hom datum

Let $\mathcal V$ be a closed symmetric monoidal model category and $\mathcal M$ a category enriched, tensored and cotensored over $\mathcal V$. The underlying ordinary category $\mathcal M_0$ has a model structure. Assume $\mathcal V$ and $\mathcal M_0$ are complete and cocomplete in the fixed small-diagram universe $w$.

Write $\underline{\mathcal M}(m,n)$ for the enriched hom object, $v\odot m$ for the tensor and $\{v,n\}$ for the cotensor. The enriched tensor–cotensor–Hom adjunction supplies $\mathcal V$-natural isomorphisms in $\mathcal V$,

$$
\underline{\mathcal M}(v\odot m,n)\cong [v,\underline{\mathcal M}(m,n)]\cong
\underline{\mathcal M}(m,\{v,n\}),
$$

where $[-,-]$ is the internal Hom of $\mathcal V$. The tensor has its coherent associative and unital action, with $(u\otimes v)\odot m\cong u\odot(v\odot m)$ and $\mathbf1\odot m\cong m$. Applying $\mathcal V(\mathbf1,-)$ gives the ordinary adjunction bijections between $\mathcal M_0(v\odot m,n)$, $\mathcal V(v,\underline{\mathcal M}(m,n))$ and $\mathcal M_0(m,\{v,n\})$.

For a $\mathcal V$-model category this underlying two-variable adjunction is Quillen, equivalently its tensor is a left Quillen bifunctor. For a cofibrant replacement $q:Q\mathbf1\to\mathbf1$ in $\mathcal V$ and each cofibrant $m$ in $\mathcal M_0$, the composite $Q\mathbf1\odot m\xrightarrow{q\odot1_m}\mathbf1\odot m\cong m$ is a weak equivalence in $\mathcal M_0$.

## Depends on

- [Ordinary model category](ordinary-model-category.md)
- [Complete and cocomplete category context](complete-and-cocomplete-category-context.md)
- [Closed symmetric monoidal model datum](closed-monoidal-model-datum.md)
- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)
- [Categories enriched in a monoidal category](../../../../CategoryTheory/enriched-categories/enriched-category.md)
- [Left Quillen bifunctors](left-quillen-bifunctor.md)
- [Quillen two-variable adjunctions](quillen-two-variable-adjunction.md)

## Sources

- E. Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, Definitions 3.7.2–3.7.3 and Remark 3.7.4, p. 38; Lemma 3.7.7, p. 39; Definition 10.1.3 and Proposition 10.1.4, p. 118; Lemma 11.4.3, p. 143; Definition 11.4.7, p. 144.
