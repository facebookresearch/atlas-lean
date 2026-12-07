# Zero-run error threshold for amplicon k-counts

This page is about k-mer based error correction of amplicon reads. It asks how to choose the error threshold, the k-count value that separates the k-mers taken as correct from the k-mers taken to contain errors.

**Setting.** In amplicon sequencing, many reads cover the same short region. For a read $r = (r_1, \dots, r_n)$ and position $p$, let $S_k(p)$ be the $k$-mer starting at $p$ and its **k-count** $KC_k(p)$ the number of occurrences of $S_k(p)$ over all reads (weighted by read multiplicity). Given an error threshold $t_{\mathrm{er}}$, a $k$-mer is **solid** if its k-count exceeds $t_{\mathrm{er}}$ and **weak** otherwise. For a k-count value $v$, the **k-count frequency** $f(v)$ is the number of distinct $k$-mers whose k-count equals $v$; so $f(v) = 0$ marks a gap, a k-count value that no $k$-mer has. How long a run of zeros must be to count as sufficiently long is a parameter of the method.

**Definition.** Amplicon k-count histograms are gappy, so instead of the first minimum of the k-count frequency $f(v)$ the threshold is the end of the first sufficiently long run of consecutive zeros of $f$; this value is the error threshold $t_{\mathrm{er}}$.

## Depends on

- [The k-mers of a string](../../../de-bruijn-graph-genome-assembly/kmers.md)

## Proof depends on

None.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky, Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012) S6, Methods, KEC algorithm, (2) Finding the error threshold, <https://doi.org/10.1186/1471-2105-13-s10-s6> (PMC3382444).
