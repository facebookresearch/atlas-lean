# Stability of finalized entries in Gap merging

This page is about the Gap merging iterations used by eGap, and the question of which parts of the interleaving vector a later iteration still needs to process once block boundaries have been found there.

**Setting.** The Gap algorithm merges BWTs $\mathrm{bwt}_1,\dots,\mathrm{bwt}_k$ of sub-collections of sequences into the multi-string BWT $\mathrm{bwt}_{1\cdots k}$, which lists each symbol in the lexicographic order of its context (the suffix following it in its own string). It runs iterations $h=1,2,\dots$, and iteration $h$ produces an interleaving vector $Z^{(h)}$ that orders the symbols by their length-$h$ context, that is, by the first $h$ symbols of their context. $Z^{(h)}$ is obtained from $Z^{(h-1)}$ by one sequential scan that distributes each symbol into the bucket of its character. A bit array $B$ marks the starts of blocks of entries sharing their length-$h$ context. A position $i$ is finalized at iteration $h$ when $B[i]$ is first set during iteration $h$. At iteration $h$, a position finalized two or more iterations earlier is one finalized at iteration $h-2$ or earlier.

**Lemma.** Positions in blocks finalized two or more iterations earlier never change again, so such ranges can be skipped.

## Sources

- L. Egidi, F. A. Louza, G. Manzini, G. P. Telles, "External memory BWT and LCP computation for sequence collections with applications", Algorithms for Molecular Biology 14:6 (2019), section "The eGap algorithm", Phase 2: BWT merging and LCP computation (the source credits this to Egidi and Manzini, SPIRE 2017, Lemma 7), <https://doi.org/10.1186/s13015-019-0140-0>, PMCID: PMC6408864.
