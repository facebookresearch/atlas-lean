# Composition closure for cyclic dinucleotide counts

Let $B=\{A,T,C,G\}$ and let $w=(w_0,\ldots,w_{n-1})$ be a word in $B$ of
length $n\ge2$. Write $N_{ab}$ for its [ordered adjacent-pair counts](nearest-neighbor-doublet-counts.md),
viewed as real numbers. For cyclic adjacency, Licinio and Guerra report
$\sum_{b\in B}(N_{ab}-N_{ba})=0$ for each $a\in B$ and take any three of
these four relations as independent (not read; unverified). Independence
here refers to the linear forms on the space of all real $B\times B$
arrays, before restricting to count arrays of cyclic words.

In weighted form, the four relations state that for any $g:B\to\mathbb R$,

$$\sum_{a,b\in B} (g(a)-g(b))N_{ab}=0.$$

For linear adjacency instead, the weighted sum equals
$g(w_0)-g(w_{n-1})$.

## Depends on

- [Nearest-neighbor doublet counts](nearest-neighbor-doublet-counts.md)

## Proof depends on

None.

## Sources

- [P. Licinio and J. C. O. Guerra, *Irreducible representation for nucleotide sequence physical properties and self-consistency of nearest-neighbor dimer sets* (Eq. 6; Double strands, Eq. 9 and surrounding discussion)][licinio2007irreducible], *Biophysical Journal* 92(6) (2007), 2000–2006, [DOI](https://doi.org/10.1529/biophysj.106.095059). The [open-access copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC1861801/) is recorded as read, including the equation images: four single-strand closure relations for circular sequences, of which any three are independent, and two independent double-strand closure relations on ten conjugate doublet counts, leaving eight independent combinations.
