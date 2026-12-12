# Algebraicity of the stack of coherent sheaves

For any separated morphism $f \colon X \to B$ of algebraic spaces of finite presentation over $S$, the stack $\mathcal{C}oh_{X/B}$ parametrizing $T$-flat finitely presented $\mathcal{O}_{X_T}$-modules with support proper over $T$ is an algebraic stack over $S$ with representable diagonal.

Let $S$ be a scheme and let $f \colon X \to B$ be a finitely presented morphism of algebraic spaces over $S$. Define the category fibered in groupoids (`Tag 08KB`, Section `Tag 08KA`)

$$\mathcal{C}oh_{X/B} \longrightarrow (\mathrm{Sch}/S)_{\mathrm{fppf}}$$

whose objects over an $S$-scheme $T$ are triples $(T, g, \mathcal{F})$ consisting of an $S$-morphism $g \colon T \to B$ and a quasi-coherent $\mathcal{O}_{X_T}$-module $\mathcal{F}$ of finite presentation that is flat over $T$ and whose scheme-theoretic support $\mathrm{Supp}(\mathcal{F})$ is proper over $T$.

**Theorem (Artin, Lieblich, Stacks Project).** If $f \colon X \to B$ is of finite presentation and separated, then $\mathcal{C}oh_{X/B}$ is an algebraic stack over $S$ (`Tag 09DS`; the flat case is `Tag 08WC`). Furthermore, the diagonal

$$\Delta \colon \mathcal{C}oh_{X/B} \longrightarrow \mathcal{C}oh_{X/B} \times \mathcal{C}oh_{X/B}$$

is representable by algebraic spaces (`Tag 08W6`), with $\mathrm{Isom}(\mathcal{F}, \mathcal{G})$ an algebraic space affine and of finite presentation over $B$ (`Tag 08K9`), and when $B \to S$ is locally of finite presentation, $\mathcal{C}oh_{X/B} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ is limit-preserving (`Tag 08KD`).

## Expansion

Decompose into: (1) representability of $\mathrm{Hom}(\mathcal{F}, \mathcal{G})$ by an affine algebraic space over $B$ (`Tag 08K6`) and of $\mathrm{Isom}(\mathcal{F}, \mathcal{G})$ by an affine finitely presented algebraic space over $B$ (`Tag 08K9`); (2) representability of the diagonal $\Delta$ (`Tag 08W6`), verification that $\mathcal{C}oh_{X/B}$ is a stack in groupoids (`Tag 08KC`), and limit preservation when $B \to S$ is locally of finite presentation (`Tag 08KD`); (3) verification of Artin's axioms over a locally Noetherian base: Rim–Schlessinger `(RS*)` (`Tag 08LQ`), finite presentation over first-order thickenings (`Tag 08W7`), finite-dimensionality of $T$ and $\mathrm{Inf}$ (`Tag 08W8`), formal-approximation equivalence (`Tag 08W9`), and openness of versality in the flat case with $S = B$ (`Tag 08WA`); and (4) algebraicity in the flat case (`Tag 08WC`) and extension to general separated finitely presented $f$ (`Tag 09DS`).

## Depends on

- [Artin's criterion for algebraicity of stacks](../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md)
- [Coherent sheaves on locally Noetherian algebraic stacks](coherent-sheaves-on-noetherian-algebraic-stacks.md)
- [Fpqc descent for quasi-coherent sheaves](../flat-descent/fpqc-descent-for-quasi-coherent-sheaves.md)

## Proof depends on

- [Artin's criterion for algebraicity of stacks](../artin-and-deligne-mumford-stacks/artins-criterion-for-algebraicity-of-stacks.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](../artin-and-deligne-mumford-stacks/rim-schlessinger-condition-for-algebraic-stacks.md)
- [Fpqc descent of finiteness and flatness of quasi-coherent sheaves](../flat-descent/fpqc-descent-of-quasi-coherent-module-properties.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 08KA](https://stacks.math.columbia.edu/tag/08KA)), Situation ([Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)), Propositions ([Tag 08K6](https://stacks.math.columbia.edu/tag/08K6), [Tag 08K9](https://stacks.math.columbia.edu/tag/08K9)), Lemmas ([Tag 08KC](https://stacks.math.columbia.edu/tag/08KC), [Tag 08KD](https://stacks.math.columbia.edu/tag/08KD), [Tag 08LQ](https://stacks.math.columbia.edu/tag/08LQ), [Tag 08W6](https://stacks.math.columbia.edu/tag/08W6), [Tag 08W7](https://stacks.math.columbia.edu/tag/08W7), [Tag 08W8](https://stacks.math.columbia.edu/tag/08W8), [Tag 08W9](https://stacks.math.columbia.edu/tag/08W9), [Tag 08WA](https://stacks.math.columbia.edu/tag/08WA)), and Theorems ([Tag 08WC](https://stacks.math.columbia.edu/tag/08WC), [Tag 09DS](https://stacks.math.columbia.edu/tag/09DS)).
- M. Lieblich, [*Remarks on the stack of coherent algebras*](https://doi.org/10.1155/IMRN/2006/75273), Int. Math. Res. Not. 2006, Art. ID 75273, 1–12.
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Theorem 4.6.2.1.
