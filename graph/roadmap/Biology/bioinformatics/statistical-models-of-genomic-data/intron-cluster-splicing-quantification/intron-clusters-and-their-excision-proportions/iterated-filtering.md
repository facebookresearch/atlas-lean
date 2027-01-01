# Iterated filtering of introns

Let $s$ be a finite set of introns, given as pairs of sites whose equality is decidable, with the pooled numbers of reads and the thresholds of a [filtering round](filtering-round.md). *Iterated filtering* of $s$ with at most $n$ rounds is defined by recursion on $n$:

- with $n = 0$, it returns $s$;
- with $n + 1$, it applies one filtering round to $s$. If this changes nothing, it returns $s$. Otherwise it continues from the new set with at most $n$ rounds.

The result [is the same](../filter-introns-eq-iterate.md) as after exactly $n$ rounds. With at most $|s|$ rounds, [one more round](../filter-round-filter-introns.md) does not change it.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).
