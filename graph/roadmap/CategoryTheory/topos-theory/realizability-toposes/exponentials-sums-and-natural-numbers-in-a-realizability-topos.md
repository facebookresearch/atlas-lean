# Exponentials, finite sums and the natural number object of a realizability topos

Let $A$ be a [partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md), and let $I : \mathbf{Ass}(A) \to \mathbf{RT}(A)$ be the embedding of the category of [assemblies](assemblies-over-a-partial-combinatory-algebra.md) on $A$ into the [standard realizability topos](standard-realizability-topos.md). Then $\mathbf{RT}(A)$ has exponentials, finite sums and a natural number object, and $I$ is full and preserves exponentials, finite sums and the natural number object.

## Depends on

- [Partial combinatory algebra](../../../ComputerScience/type-systems-and-lambda-calculi/partial-combinatory-algebras/partial-combinatory-algebra.md)
- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)
- [The standard realizability topos over a partial combinatory algebra](standard-realizability-topos.md)

## Proof depends on

None.

## Expansion

- Define an exponential of objects $B$ and $C$ in a category with finite products as an object $C^B$ with a morphism $\mathrm{ev}:C^B\times B\to C$ such that every morphism $g:A\times B\to C$ equals $\mathrm{ev}\circ(h\times\mathrm{id}_B)$ for a unique $h:A\to C^B$ (used without definition in Longley, 1994, Theorem 1.3.8).
- Define finite sums in a category as finite coproducts, that is, an initial object and a coproduct of every pair of objects (used without definition in Longley, 1994, Theorem 1.3.8).
- Define a natural number object in a category with a terminal object $1$ as an object $N$ with morphisms $0:1\to N$ and $s:N\to N$ such that for every object $X$ with morphisms $x:1\to X$ and $f:X\to X$ there is a unique $h:N\to X$ with $h0=x$ and $hs=fh$ (used without definition in Longley, 1994, Theorem 1.3.8).
- Prove that $\mathbf{RT}(A)$ has exponentials (used without proof in Longley, 1994, Theorem 1.3.8, citing Hyland, *The effective topos*, 1982).
- Prove that $\mathbf{RT}(A)$ has finite sums (used without proof in Longley, 1994, Theorem 1.3.8, citing Hyland, *The effective topos*, 1982).
- Prove that $\mathbf{RT}(A)$ has a natural number object (used without proof in Longley, 1994, Theorem 1.3.8, citing Hyland, *The effective topos*, 1982).
- Prove that $I$ is full (used without proof in Longley, 1994, Theorem 1.3.8, citing Hyland, *The effective topos*, 1982).
- Prove that $I$ preserves exponentials (used without proof in Longley, 1994, Theorem 1.3.8, citing Hyland, *The effective topos*, 1982).
- Prove that $I$ preserves finite sums (used without proof in Longley, 1994, Theorem 1.3.8, citing Hyland, *The effective topos*, 1982).
- Prove that $I$ preserves the natural number object (used without proof in Longley, 1994, Theorem 1.3.8, citing Hyland, *The effective topos*, 1982).

## Sources

- J. R. Longley, *Realizability Toposes and Language Semantics*, PhD thesis, University of Edinburgh, 1994; issued as report ECS-LFCS-95-332, University of Edinburgh, 1995. Read in the public [DVI file](https://era.ed.ac.uk/bitstreams/76b6df0d-dabf-425b-ae2d-0bcecbe91640/download) in the [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/402); page numbers are those printed in the thesis: Definition 1.3.7 and Theorem 1.3.8 (p. 48).
