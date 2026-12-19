# Universal property of the exact completion of a regular category

Let $\mathcal C$ be a regular category, with [exact completion](standard-realizability-topos.md) $I : \mathcal C \to \mathrm{EC}(\mathcal C)$. For regular categories $\mathcal D$ and $\mathcal E$, write $\mathbf{Ex}[\mathcal D, \mathcal E]$ for the category of exact [functors](../../categories-and-functors/functor.md) $\mathcal D \to \mathcal E$ and all [natural transformations](../../categories-and-functors/natural-transformation.md) between them. For every [exact category](standard-realizability-topos.md) $\mathcal E$, the functor

$$
(-) \circ I : \mathbf{Ex}[\mathrm{EC}(\mathcal C), \mathcal E] \to \mathbf{Ex}[\mathcal C, \mathcal E]
$$

is part of an [equivalence of categories](../../categories-and-functors/equivalence-of-categories.md). In particular, for every exact functor $F : \mathcal C \to \mathcal E$ there is an exact functor $\tilde F : \mathrm{EC}(\mathcal C) \to \mathcal E$, unique up to isomorphism, with $\tilde F \circ I \cong F$.

## Depends on

- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)
- [Natural transformation](../../categories-and-functors/natural-transformation.md)
- [Equivalence of categories](../../categories-and-functors/equivalence-of-categories.md)
- [Functor](../../categories-and-functors/functor.md)

## Proof depends on

None.

## Expansion

- Define a category to be regular when it has finite limits and coequalizers of kernel pairs and the pullback of a regular epimorphism along any morphism is a regular epimorphism (Longley, 1994, Definition 1.2.9).
- Define a functor between regular categories to be exact when it preserves finite limits and coequalizers of kernel pairs (Longley, 1994, Section 1.2.2, the paragraph after Proposition 1.2.12).
- Prove that for every regular category $\mathcal C$ and every exact category $\mathcal E$, $(-) \circ I$ is part of an equivalence $\mathbf{Ex}[\mathrm{EC}(\mathcal C), \mathcal E] \simeq \mathbf{Ex}[\mathcal C, \mathcal E]$ (used without proof in Longley, 1994, Theorem 1.3.6, citing Freyd and Scedrov, *Categories, Allegories*, §2.169).

## Sources

- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download) in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402); page numbers are those printed in the thesis: Definition 1.2.9 and the paragraph after Proposition 1.2.12 (pp. 41–43); Definition 1.3.3 and Theorem 1.3.6 (pp. 46–47).
