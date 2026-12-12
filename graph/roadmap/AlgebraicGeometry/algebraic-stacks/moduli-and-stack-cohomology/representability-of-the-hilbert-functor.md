# Representability of the Hilbert functor by an algebraic space

For a separated finitely presented morphism $f \colon X \to B$ of algebraic spaces, the Hilbert functor $\mathrm{Hilb}_{X/B}$ parametrizing $T$-flat finitely presented closed subspaces $Z \subset X_T$ proper over $T$ is representable by an algebraic space locally of finite presentation over $B$.

Let $S$ be a scheme and let $f \colon X \to B$ be a finitely presented morphism of algebraic spaces over $S$. The **Hilbert functor** (`Tag 0CZY`)

$$\mathrm{Hilb}_{X/B} \colon (\mathrm{Sch}/B)_{\mathrm{fppf}}^{\mathrm{op}} \longrightarrow \mathrm{Set}$$

assigns to a $B$-scheme $T \to B$ the set of closed subspaces $Z \subset X_T$ such that the composition $Z \to X_T \to T$ is proper, flat, and of finite presentation.

**Theorem (Artin's Hilbert space representability).** If $f \colon X \to B$ is of finite presentation and separated, then:

1. $\mathrm{Hilb}_{X/B}$ is canonically isomorphic to the Quot functor $\mathrm{Quot}_{\mathcal{O}_X / X / B}$, via $Z \mapsto [\mathcal{O}_{X_T} \twoheadrightarrow i_* \mathcal{O}_Z]$ (`Tag 0D00`);
2. $\mathrm{Hilb}_{X/B}$ is representable by an algebraic space locally of finite presentation over $B$ (`Tag 0D01`); and
3. as an immediate application, if $Z \to B$ is flat, proper, and of finite presentation and $X \to B$ is separated and of finite presentation, then the graph map $\mathrm{Mor}_B(Z, X) \to \mathrm{Hilb}_{Z \times_B X / B}$ is representable by open immersions (`Tag 0D1B`), so the Hom functor $\mathrm{Mor}_B(Z, X)$ is representable by an algebraic space locally of finite presentation over $B$ (`Tag 0D1C`).

## Depends on

- [Representability of the Quot functor by an algebraic space](representability-of-the-quot-functor.md)
- [Point](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/points-of-the-hilbert-functor/point.md)

## Proof depends on

- [Representability of the Quot functor by an algebraic space](representability-of-the-quot-functor.md)
- [Point](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/points-of-the-hilbert-functor/point.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Situation ([Tag 0CZY](https://stacks.math.columbia.edu/tag/0CZY)), Lemma ([Tag 0D00](https://stacks.math.columbia.edu/tag/0D00)), Proposition ([Tag 0D01](https://stacks.math.columbia.edu/tag/0D01)), Lemma ([Tag 0D1B](https://stacks.math.columbia.edu/tag/0D1B)), and Proposition ([Tag 0D1C](https://stacks.math.columbia.edu/tag/0D1C)).
- M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor of K. Kodaira)*, Univ. Tokyo Press, 1969, Corollary 6.2.
- A. Grothendieck, *Techniques de construction et théorèmes d'existence en géométrie algébrique IV: Les schémas de Hilbert*, Séminaire Bourbaki 6 (1960–1961), Exp. 221, pp. 249–276.
