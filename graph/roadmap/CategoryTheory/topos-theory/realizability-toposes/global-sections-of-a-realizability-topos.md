# The global-sections functor of a realizability topos has a right adjoint

Let $A$ be a [partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md). Let $\Gamma : \mathbf{Ass}(A) \to \mathbf{Set}$ be the underlying-set [functor](../../categories-and-functors/functor.md), $\Gamma X = |X|$, on [assemblies](assemblies-over-a-partial-combinatory-algebra.md), let $\nabla : \mathbf{Set} \to \mathbf{Ass}(A)$ be the functor with $|\nabla S| = S$ and $\|s\| = A$ for every $s \in S$, and let $I : \mathbf{Ass}(A) \to \mathbf{RT}(A)$ be the embedding into the [standard realizability topos](standard-realizability-topos.md). Put $\Gamma' = \mathbf{RT}(A)(1, -) : \mathbf{RT}(A) \to \mathbf{Set}$, where $1$ is a [terminal object](../../limits-and-colimits/shapes-of-limits/terminal-object.md) of $\mathbf{RT}(A)$, and $\nabla' = I \nabla$. Then $\Gamma'$ and $\nabla'$ are exact functors, $\Gamma \cong \Gamma' I$, $\Gamma' \nabla' \cong \mathrm{id}_{\mathbf{Set}}$, and $\Gamma'$ is [left adjoint](../../adjunctions-and-kan-extensions/adjunction.md) to $\nabla'$.

## Depends on

- [Partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)
- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)
- [Adjunction between functors](../../adjunctions-and-kan-extensions/adjunction.md)
- [Terminal object](../../limits-and-colimits/shapes-of-limits/terminal-object.md)
- [Functor](../../categories-and-functors/functor.md)

## Proof depends on

- [The exact completion of a regular category is exact](exact-completion-of-a-regular-category-is-exact.md)
- [Universal property of the exact completion of a regular category](universal-property-of-the-exact-completion.md)
- [Exponentials, finite sums and the natural number object of a realizability topos](exponentials-sums-and-natural-numbers-in-a-realizability-topos.md)

## Expansion

- Define a functor between regular categories to be exact when it preserves finite limits and coequalizers of kernel pairs (Longley, 1994, Section 1.2.2, the paragraph after Proposition 1.2.12).
- Prove that $\Gamma$ is left adjoint to $\nabla$ and that $\Gamma \nabla = \mathrm{id}_{\mathbf{Set}}$ (Longley, 1994, Proposition 1.2.15).
- Prove that $\Gamma$ is naturally isomorphic to $\mathbf{Ass}(A)(1, -)$ (used without proof in Longley, 1994, Section 1.2.3, the paragraph after Definition 1.2.14).
- Prove that $\nabla : \mathbf{Set} \to \mathbf{Ass}(A)$ is an exact functor (used without proof in Longley, 1994, Section 1.2.3, the paragraph after Definition 1.2.13).
- Prove that every object of $\mathbf{RT}(A)$ that is not initial admits a morphism from the terminal object $1$ (used without proof in Longley, 1994, proof of Proposition 1.3.9).

## Sources

- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download) in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402); page numbers are those printed in the thesis: the paragraph after Proposition 1.2.12 (p. 43); Definition 1.2.13 and the paragraph after it (p. 43); Definition 1.2.14, the paragraph after it and Proposition 1.2.15 (p. 44); Proposition 1.3.9 and its proof (pp. 48–49).
