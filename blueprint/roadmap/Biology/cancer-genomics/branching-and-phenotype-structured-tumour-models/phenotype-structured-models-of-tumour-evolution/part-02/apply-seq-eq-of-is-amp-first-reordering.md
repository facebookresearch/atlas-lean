# Amp-first reordering

**Amp-first reordering** (Cordonnier and Lafond, Proposition 2). Let $u$ and $v$ be
copy-number profiles of the same dimension, $v$ without null positions, and let the sequence of
events $E$ transform $u$ into $v$, $u\langle E\rangle = v$. Then every amp-first reordering $E'$
of $E$ (a permutation of $E$ in which all amplifications precede all deletions) also transforms
$u$ into $v$: $u\langle E'\rangle = v$. The source also assumes that $u$ has no null position,
which follows from the other hypotheses (`applySeq_eq_zero`).

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Proposition 2, https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
