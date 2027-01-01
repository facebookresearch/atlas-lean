# Distinct palindromes and richness

Let $w$ be a finite word of length $n$ over any alphabet. Count its palindromic factors
(contiguous subwords) by value, counting the empty word once. There are at most $n+1$.

Equality, called *richness*, holds if and only if every nonempty prefix $v$ of $w$ has the
following property: its longest palindromic suffix occurs exactly once in $v$. Occurrences
at different starting positions count separately, even when they overlap. The empty word
is rich, with no nonempty prefixes to test.

## Sources

X. Droubay, J. Justin and G. Pirillo, *Episturmian words and some constructions of de Luca
and Rauzy*, Theoretical Computer Science 255 (2001), 539–553 (not read; unverified).
