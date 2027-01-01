# K-mer spectrum read error correction

Correction of sequencing errors from the abundance of k-mers across reads, including the signatures single errors leave in k-mer coverage.

## Error-region length signatures of single-nucleotide read errors

The [length signatures](../../../error-region-length-signatures/README.md) describe a single
error in a read $r$ of length $n$ over any alphabet. Number positions from $0$ and let $k$ be a
nonnegative integer. Fix any rule classifying words as solid or weak. For example, the
[count rule](../../../error-region-length-signatures/is-solid.md) calls a word solid exactly when
its [$k$-count](../../../error-region-length-signatures/k-count.md), the number of its occurrences
as a $k$-mer across a multiset of reads, exceeds a fixed nonnegative integer threshold.

Consider a [non-tail](../../../error-region-length-signatures/is-tail.md)
[error region](../../../error-region-length-signatures/is-error-region.md): a maximal nonempty
interval $[b,e]$ of weak $k$-mer starts with $0<b$ and $e+k<n$. Write $\ell=e-b+1$.
Suppose a [single error](../../../error-region-length-signatures/single-error.md) changes a true
sequence $t$ into $r$ and [causes the region](../../../error-region-length-signatures/caused-by.md):
a $k$-mer of $r$ is solid exactly when it matches a window of $t$ at the same offset from the
start or from the end. No such region exists for $k=0$ or $k>n$.

**Length signatures (Lemma 1).**

- [Substitution](../../../error-region-length-signatures/region-length-of-rep.md) of one letter
  by a different letter: $\ell=k$.
- [Insertion](../../../error-region-length-signatures/region-length-of-ins.md) leaving a maximal
  run of $p\ge 1$ copies of the inserted letter: $\ell+p=k+1$. If $p\ge 2$, the next $p-1$ letters
  after $r_e$ all equal $r_e$.
- [Deletion](../../../error-region-length-signatures/region-length-of-del.md) from a maximal run
  of $m+1$ identical letters, $m\ge 0$: $\ell+m+1=k$. If $m\ge 1$, the next $m$ letters after
  $r_e$ are copies of a single letter different from $r_e$.

Neither an [insertion with $p>k$](../../../error-region-length-signatures/preserved-of-ins-of-lt.md)
nor a [deletion with $m+1\ge k$](../../../error-region-length-signatures/preserved-of-del-of-le.md)
can cause such a region.

**Uniqueness and ambiguity.** Compare two single errors that cause the same region of $r$ for
the same $k$ and solidity rule. For a
[short region](../../../error-region-length-signatures/error-type-eq-and-eq-of-region-length-ad.md)
($\ell+1<k$), the two errors have the same type (including the run parameter) and the same true
sequence. [Different error types](../../../error-region-length-signatures/ambiguous-of-error-type-ne.md)
are possible only for a substitution versus an insertion with $p=1$ when $\ell=k$, or an insertion
with $p=2$ versus a deletion with $m=0$ when $\ell+1=k$ and $r_e=r_{e+1}$.

## Depends on

- [The k-mers of a string](../../../de-bruijn-graph-genome-assembly/kmers.md)

## Remarks

The source's claims beyond the statement above.

Skums et al. (Methods, k-mer based error correction, Lemma 1 and Algorithm 1) (not read; unverified)
describe two heuristics. In ambiguous cases they favour the correction producing a solid $k$-mer
with the highest $k$-count. They set the threshold at the end of the first sufficiently long run
of empty bins in the $k$-count histogram rather than at its first minimum.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky,
  Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC
  Bioinformatics 13(Suppl 10) (2012) S6, Methods, k-mer based error correction, Lemma 1 and
  Algorithm 1, <https://doi.org/10.1186/1471-2105-13-s10-s6> (PMC3382444).
