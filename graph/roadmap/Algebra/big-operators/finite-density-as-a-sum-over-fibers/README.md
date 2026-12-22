# Finite density as a sum over fibers

Let $t$ be a finite subset of a finite type $B$, and let $f:B\to A$, where $A$ has decidable equality. For a finite set $S$ containing $f(t)$, the density of $t$ in $B$, defined as $|t|/|B|$ in the nonnegative rationals, equals the sum over $a\in S$ of the densities in $B$ of the fibers $\{b\in t\mid f(b)=a\}$. Here $|u|$ denotes the cardinality of a finite set $u$. Division in the nonnegative rationals uses $0^{-1}=0$, so the density is zero when $B$ is empty.

## Idea

The fibers partition $t$. Dividing each fiber size by the same denominator $|B|$ turns the sum of their sizes into a sum of densities.

## Statements

- [Finite density as a sum over fibers](statement.md) — `Finset.dens_eq_sum_dens_fiberwise`.
