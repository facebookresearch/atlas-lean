# Algebraicity of the stack of coherent sheaves

For any separated morphism $f \colon X \to B$ of algebraic spaces of finite presentation over $S$, the stack $\mathcal{C}oh_{X/B}$ parametrizing $T$-flat finitely presented $\mathcal{O}_{X_T}$-modules with support proper over $T$ is an algebraic stack over $S$ with representable diagonal.

Let $S$ be a scheme and let $f \colon X \to B$ be a finitely presented morphism of algebraic spaces over $S$. Define the category fibered in groupoids (`Tag 08KB`, Section `Tag 08KA`)

$$\mathcal{C}oh_{X/B} \longrightarrow (\mathrm{Sch}/S)_{\mathrm{fppf}}$$

whose objects over an $S$-scheme $T$ are triples $(T, g, \mathcal{F})$ consisting of an $S$-morphism $g \colon T \to B$ and a quasi-coherent $\mathcal{O}_{X_T}$-module $\mathcal{F}$ of finite presentation that is flat over $T$ and whose scheme-theoretic support $\mathrm{Supp}(\mathcal{F})$ is proper over $T$.

**Theorem (Artin, Lieblich, Stacks Project).** If $f \colon X \to B$ is of finite presentation and separated, then $\mathcal{C}oh_{X/B}$ is an algebraic stack over $S$ (`Tag 09DS`; the flat case is `Tag 08WC`). Furthermore, the diagonal

$$\Delta \colon \mathcal{C}oh_{X/B} \longrightarrow \mathcal{C}oh_{X/B} \times \mathcal{C}oh_{X/B}$$

is representable by algebraic spaces (`Tag 08W6`), with $\mathrm{Isom}(\mathcal{F}, \mathcal{G})$ an algebraic space affine and of finite presentation over $B$ (`Tag 08K9`), and when $B \to S$ is locally of finite presentation, $\mathcal{C}oh_{X/B} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ is limit-preserving (`Tag 08KD`).

## Expansion

Prove the base-change and change-of-base results used to reduce to a scheme $B$ and to $S=B$: Quot, Remark [Tag 08LP](https://stacks.math.columbia.edu/tag/08LP), and Algebraic Stacks, Sections [Tag 03YJ](https://stacks.math.columbia.edu/tag/03YJ) and [Tag 04X4](https://stacks.math.columbia.edu/tag/04X4).

Prove that a separated finitely presented morphism $X\to\operatorname{Spec}(\Lambda)$ descends along $\Lambda=\operatorname{colim}_i\Lambda_i$, with each $\Lambda_i$ a finite type $\mathbf{Z}$-algebra, as in Limits of Spaces, Lemmas [Tag 07SK](https://stacks.math.columbia.edu/tag/07SK) and [Tag 0851](https://stacks.math.columbia.edu/tag/0851).

Prove that a finite type $\mathbf{Z}$-algebra is a G-ring, as in More on Algebra, Proposition [Tag 07PX](https://stacks.math.columbia.edu/tag/07PX).

Prove the strong formal effectiveness used to apply Artin's Axioms, Lemma [Tag 0CXU](https://stacks.math.columbia.edu/tag/0CXU), using Flatness on Spaces, Theorem [Tag 0CXB](https://stacks.math.columbia.edu/tag/0CXB).

## Depends on

- [Artin's criterion for algebraicity of stacks](../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md)
- [Coherent sheaves on locally Noetherian algebraic stacks](coherent-sheaves-on-noetherian-algebraic-stacks.md)
- [Fpqc descent for quasi-coherent sheaves](../flat-descent/fpqc-descent-for-quasi-coherent-sheaves.md)

## Proof depends on

- [Artin's criterion for algebraicity of stacks](../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](../artin-and-deligne-mumford-stacks/rim-schlessinger-condition-for-algebraic-stacks.md)
- [Fpqc descent of finiteness and flatness of quasi-coherent sheaves](../flat-descent/fpqc-descent-of-quasi-coherent-module-properties.md)

- [The coherent-sheaf category is a stack in groupoids](stack-of-coherent-sheaves/stack-in-groupoids.md)
- [The Isom functor for flat modules with proper support is affine of finite presentation](stack-of-coherent-sheaves/isom-affine-of-finite-presentation.md)
- [Representability of the diagonal of the coherent-sheaf category](stack-of-coherent-sheaves/representable-diagonal.md)
- [Limit preservation for the coherent-sheaf category](stack-of-coherent-sheaves/limit-preservation.md)
- [Rim–Schlessinger pushout equivalence for the coherent-sheaf category](stack-of-coherent-sheaves/rim-schlessinger-pushout-equivalence.md)
- [Finite-dimensional tangent and infinitesimal automorphism spaces for coherent sheaves](stack-of-coherent-sheaves/finite-dimensional-tangent-and-automorphism-spaces.md)
- [Effectiveness of formal objects in the coherent-sheaf category](stack-of-coherent-sheaves/effectiveness-of-formal-objects.md)
- [Strong formal effectiveness implies openness of versality](../artin-and-deligne-mumford-stacks/strong-formal-effectiveness-implies-openness-of-versality.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 08KA](https://stacks.math.columbia.edu/tag/08KA)), Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)), Propositions ([Tag 08K6](https://stacks.math.columbia.edu/tag/08K6), [Tag 08K9](https://stacks.math.columbia.edu/tag/08K9)), Lemmas ([Tag 08KC](https://stacks.math.columbia.edu/tag/08KC), [Tag 08KD](https://stacks.math.columbia.edu/tag/08KD), [Tag 08LQ](https://stacks.math.columbia.edu/tag/08LQ), [Tag 08W6](https://stacks.math.columbia.edu/tag/08W6), [Tag 08W7](https://stacks.math.columbia.edu/tag/08W7), [Tag 08W8](https://stacks.math.columbia.edu/tag/08W8), [Tag 08W9](https://stacks.math.columbia.edu/tag/08W9), [Tag 08WA](https://stacks.math.columbia.edu/tag/08WA)), and Theorems ([Tag 08WC](https://stacks.math.columbia.edu/tag/08WC), [Tag 09DS](https://stacks.math.columbia.edu/tag/09DS)).
- M. Lieblich, [*Remarks on the stack of coherent algebras*](https://doi.org/10.1155/IMRN/2006/75273), Int. Math. Res. Not. 2006, Art. ID 75273, 1–12.
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Theorem 4.6.2.1.
