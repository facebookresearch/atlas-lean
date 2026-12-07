# Highest-k-count rule for ambiguous error regions

This page is about k-mer based error correction of amplicon reads. It asks which correction to apply when the length of an error region, and the bases after it, do not tell which single-nucleotide error caused the region.

**Setting.** In amplicon sequencing, many reads cover the same short region. For a read $r = (r_1, \dots, r_n)$ and position $p$, let $S_k(p)$ be the $k$-mer starting at $p$ and its **k-count** $KC_k(p)$ the number of occurrences of $S_k(p)$ over all reads (weighted by read multiplicity). Given an error threshold $t_{\mathrm{er}}$, a $k$-mer is **solid** if its k-count exceeds $t_{\mathrm{er}}$ and **weak** otherwise. An **error region** of $r$ is a maximal interval $x = [b, e]$ of start positions of weak $k$-mers, with length $l(x) = e - b + 1$; it is a **tail** if it touches either end of the read ($b = 1$ or $e = n - k + 1$).

**Error types and corrections.** A substitution replaces one nucleotide by another; a **simple insertion** inserts a nucleotide without creating a homopolymer; a deletion removes one nucleotide. A **correction** of an error is the edit of the read that undoes it: replacing the substituted base by one of the three other bases, removing the inserted base, or putting back the deleted base.

**Definition.** For a non-tail error region $x = [b, e]$ of a read $r$ caused by a single isolated nucleotide error, only $l(x) = k$ (substitution versus simple insertion) and $l(x) = k - 1$ with $r_e = r_{e+1}$ (insertion versus deletion) are ambiguous, and are resolved by choosing the correction that creates the solid $k$-mer of highest k-count.

## Depends on

- [The k-mers of a string](../../../de-bruijn-graph-genome-assembly/kmers.md)
- [Error-region length signatures of read errors](error-region-length-signatures-of-read-errors.md)

## Proof depends on

None.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky, Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012) S6, Methods, KEC algorithm, (4a) Error correction in "short" error regions, Algorithm 1, step 1, <https://doi.org/10.1186/1471-2105-13-s10-s6> (PMC3382444).
