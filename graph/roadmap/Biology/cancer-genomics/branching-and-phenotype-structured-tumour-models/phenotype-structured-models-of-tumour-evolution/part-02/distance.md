# Transformation distance

The $f$-distance from a copy-number profile $u$ to a profile $v$
of the same dimension is the least cost of a sequence of events transforming $u$ into $v$,
$d_f(u, v) = \inf \{\mathrm{cost}_f(u, E) : u\langle E\rangle = v\}$, the infimum taken in
$\mathbb{N} \cup \{\infty\}$. When no sequence transforms $u$ into $v$, the infimum is over the
empty set and $d_f(u, v) = \infty$ by convention; the source leaves $d_f(u, v)$ undefined in that
case.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
