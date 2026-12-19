# Projective assemblies are those isomorphic to partitioned assemblies

Let $A$ be a [partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md). Assuming the axiom of choice, an [assembly](assemblies-over-a-partial-combinatory-algebra.md) $X$ on $A$ is a projective object of $\mathbf{Ass}(A)$ if and only if it is isomorphic to an assembly $X'$ in which the set $\|x\|_{X'}$ of realizers of every $x \in |X'|$ is a singleton.

## Depends on

- [Partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)

## Proof depends on

None.

## Expansion

- Define a regular epimorphism as a morphism that is the coequalizer of some pair of morphisms (Longley, 1994, Section 1.2.2, the paragraph after Definition 1.2.9).
- Define an object $X$ to be projective when for every regular epimorphism $e:Y\to Z$ and every morphism $f:X\to Z$ there is a morphism $g:X\to Y$ with $f=eg$ (Longley, 1994, Definition 2.4.8).
- Prove that in a category with pullbacks a morphism is a regular epimorphism if and only if it is the coequalizer of its own kernel pair (used without proof in Longley, 1994, the paragraph after Definition 1.2.9).
- Prove that the coequalizer of the kernel pair of a morphism $e : Y \to Z$ of assemblies is the function from $|Y|$ onto $e(|Y|)$, tracked by $\mathsf i = \mathsf s \mathsf k \mathsf k$, into the assembly $W$ with $|W| = e(|Y|)$ and $\|w\|_W = \bigcup_{e(y) = w} \|y\|_Y$ (Longley, 1994, Proposition 1.2.10).

## Sources

- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download) in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402); page numbers are those printed in the thesis: Definition 1.2.9, the paragraph after it and Proposition 1.2.10 with its proof (pp. 41–42); Definition 2.4.8 and Proposition 2.4.10 with its proof (pp. 84–86).
