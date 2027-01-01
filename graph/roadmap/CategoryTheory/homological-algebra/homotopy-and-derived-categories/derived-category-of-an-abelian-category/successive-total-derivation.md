# Comparing successive and composite total derivations

For additive functors $F:\mathcal A\to\mathcal B$ and $G:\mathcal B\to\mathcal C$ between
module categories, the comparisons to study have directions

$$
(\mathbf L G)(\mathbf L F)\longrightarrow\mathbf L(GF),\qquad
\mathbf R(GF)\longrightarrow(\mathbf R G)(\mathbf R F).
$$

Treat left and right derivation independently, assuming existence of the three total
derivations on the side under consideration.

## Expansion

1. Form the left comparison by composing the two counits, the right comparison by
   composing the two units, and applying the universal property for $GF$.
2. For K-projective replacements $P\to X$, require the counit of $\mathbf L G$ to be
   invertible at every $F^\bullet P$, where the superscript denotes termwise application.
   Prove invertibility of the left comparison under this condition. Include the case
   in which $F^\bullet$ preserves K-projectives.
3. For K-injective replacements $X\to I$, require the unit of $\mathbf R G$ to be
   invertible at every $F^\bullet I$. Prove invertibility of the right comparison under
   this condition, in particular when $F^\bullet$ preserves K-injectives.
4. Check naturality in both functors. In other abelian categories retain chosen derived
   categories and the relevant replacement hypotheses. Any criterion phrased using
   acyclicity of individual terms must justify the comparison on the whole complex.

## Depends on

- [Additive functors](../../../additive-and-abelian-categories/additive-and-linear-functors/additive-functors/statement.md)
- [The derived category](derived-category.md)
- [Left derivation along a localization](../../resolutions-and-derived-functors/total-derived-functors/left-derivation-along-a-localization/statement.md)
- [Right derivation along a localization](../../resolutions-and-derived-functors/total-derived-functors/right-derivation-along-a-localization/statement.md)
- [Computation on K-projective models](total-left-on-k-projectives.md)
- [Computation on K-injective models](total-right-on-k-injectives.md)
- [Natural transformations](../../../categories-and-functors/natural-transformation.md)

## Proof depends on

- [Uniqueness and naturality on models](derived-model-naturality.md)
- [Maps out of a K-projective complex](maps-from-k-projectives.md)
- [Maps into a K-injective complex](maps-to-k-injectives.md)

## Sources

- Further reading: Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [The Derived Category](https://doi.org/10.1017/CBO9781139644136) (not read; unverified).
- Further reading: Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5) (not read; unverified).
