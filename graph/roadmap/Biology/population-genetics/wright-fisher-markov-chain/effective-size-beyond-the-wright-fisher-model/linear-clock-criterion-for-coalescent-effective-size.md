# A linear clock for coalescent effective size

Consider the ancestry of a fixed sample in a discrete-generation population model with demographic variation, including population subdivision. Let $N$ be the population scale and $A_N(\tau)$ the number of distinct ancestors $\tau$ generations back. Let $A(t)$ count the ancestral lineages of a sample of the same size in the standard Kingman coalescent at time $t$.

In the convention of Sjödin and coauthors, the criterion for a **coalescent effective population size** is convergence of the ancestral process to the standard coalescent with a constant change of speed. In the authors' lineage-count notation this averaging condition is

$$
A_N(\lfloor Nt\rfloor)\longrightarrow A(ct)\qquad (N\to\infty),
$$

with a single positive constant $c$ independent of $t$. For a subdivided population the comparison is with one panmictic population. A limit that retains a structured coalescent instead of this linear rescaling does not qualify.

## Depends on

- [Generator of Kingman's block-counting process](../../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Structured coalescent for n lineages with a general migration matrix](../../../coalescent-theory/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md)

## Proof depends on

None.

## Related results

- [Fast migration gives Kingman's coalescent with an effective population size](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/separation-of-time-scales-fast-migration-gives-k.md)
- [Coalescent effective size under random population-size fluctuations](../../effective-population-size/coalescent-effective-size-under-random-population-size-fluctuations.md)

## Sources

- P. Sjödin, I. Kaj, S. Krone, M. Lascoux and M. Nordborg, [*On the Meaning and Existence of an Effective Population Size*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1449138/), Genetics 169(2) (2005), 1061–1070, Introduction, fourth paragraph (time-independent scaling), “The coalescent”, the paragraph introducing $A_N$ and $A$ and the following paragraph (averaging and excluded limits), “Structured populations”, first four paragraphs, and “Discussion”, first paragraph.
