# Complete returns characterise richness

Let $w$ be a finite word over any alphabet. It is *rich* if it has $|w|+1$ distinct
palindromic factors, counting the empty word. A factor is a contiguous subword.

For a nonempty palindrome $p$, a *complete return* to $p$ is a word $r$ longer than $p$
with $p$ as both a prefix and a suffix, and with no occurrence of $p$ at a position
$i$ strictly between $0$ and $|r|-|p|$. Positions start at zero. The two occurrences may overlap.

The word $w$ is rich if and only if every factor of $w$ that is a complete return to a
nonempty palindrome is itself a palindrome. This includes the empty word, which has no such factors.

## Sources

A. Glen, J. Justin, S. Widmer and L. Q. Zamboni, *Palindromic richness*, European Journal
of Combinatorics 30 (2009), §2 (not read; unverified).
