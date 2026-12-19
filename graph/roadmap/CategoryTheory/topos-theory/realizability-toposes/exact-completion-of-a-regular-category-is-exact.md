# The exact completion of a regular category is exact

Let $\mathcal C$ be a regular category, and let $\mathrm{EC}(\mathcal C)$ be its [exact completion](standard-realizability-topos.md), with the [functor](../../categories-and-functors/functor.md) $I : \mathcal C \to \mathrm{EC}(\mathcal C)$ given by $I(X) = (X, \delta_X)$ on objects, with $\delta_X : X \rightarrowtail X \times X$ the diagonal relation on $X$, and by $I(f) = \langle \mathrm{id}_X, f \rangle : X \rightarrowtail X \times Y$ on a morphism $f : X \to Y$. Then $\mathrm{EC}(\mathcal C)$ is an [exact category](standard-realizability-topos.md), and $I$ is an exact functor.

## Depends on

- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)
- [Functor](../../categories-and-functors/functor.md)

## Proof depends on

None.

## Expansion

- Define a category to be regular when it has finite limits and coequalizers of kernel pairs and the pullback of a regular epimorphism along any morphism is a regular epimorphism (Longley, 1994, Definition 1.2.9).
- Define a functor between regular categories to be exact when it preserves finite limits and coequalizers of kernel pairs (Longley, 1994, Section 1.2.2, the paragraph after Proposition 1.2.12).
- Prove that for every regular category $\mathcal C$, $\mathrm{EC}(\mathcal C)$ is an exact category (used without proof in Longley, 1994, Proposition 1.3.5, citing Freyd and Scedrov, *Categories, Allegories*, §2.16).
- Prove that for every regular category $\mathcal C$, the functor $I : \mathcal C \to \mathrm{EC}(\mathcal C)$ is exact (used without proof in Longley, 1994, Proposition 1.3.5, citing Freyd and Scedrov, *Categories, Allegories*, §2.16).

## Sources

- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download) in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402); page numbers are those printed in the thesis: Definition 1.2.9 and the paragraph after Proposition 1.2.12 (pp. 41–43); Definitions 1.3.2–1.3.3, Remark 1.3.4 and Proposition 1.3.5 (pp. 46–47).
