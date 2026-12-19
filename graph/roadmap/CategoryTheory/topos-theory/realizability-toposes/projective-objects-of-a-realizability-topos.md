# Projective objects of a realizability topos come from projective assemblies

Let $A$ be a [partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md), and let $I : \mathbf{Ass}(A) \to \mathbf{RT}(A)$ be the embedding of the category of [assemblies](assemblies-over-a-partial-combinatory-algebra.md) on $A$ into the [standard realizability topos](standard-realizability-topos.md).

1. An assembly $X$ is a projective object of $\mathbf{Ass}(A)$ if and only if $IX$ is a projective object of $\mathbf{RT}(A)$.
2. Every projective object of $\mathbf{RT}(A)$ is isomorphic to $IX$ for some assembly $X$.

## Depends on

- [Partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)
- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)

## Proof depends on

- [The exact completion of a regular category is exact](exact-completion-of-a-regular-category-is-exact.md)
- [Exponentials, finite sums and the natural number object of a realizability topos](exponentials-sums-and-natural-numbers-in-a-realizability-topos.md)

## Expansion

- Define a regular epimorphism as a morphism that is the coequalizer of some pair of morphisms (Longley, 1994, Section 1.2.2, the paragraph after Definition 1.2.9).
- Define an object $X$ to be projective when for every regular epimorphism $e:Y\to Z$ and every morphism $f:X\to Z$ there is a morphism $g:X\to Y$ with $f=eg$ (Longley, 1994, Definition 2.4.8).
- Prove that for every object $Z$ of $\mathbf{RT}(A)$ there are an assembly $Z'$ and a regular epimorphism $IZ' \to Z$ (used without proof in Longley, 1994, proof of Proposition 2.4.9).
- Prove that in a regular category every morphism factors, uniquely up to isomorphism, as a regular epimorphism followed by a monomorphism (used without proof in Longley, 1994, Proposition 1.2.12(ii)).

## Sources

- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download) in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402); page numbers are those printed in the thesis: the paragraph after Definition 1.2.9 and Proposition 1.2.12 (pp. 41–43); Definition 2.4.8, Proposition 2.4.9 and its proof (pp. 84–85).
