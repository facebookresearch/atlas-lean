# Occurrences read off the Z-array

Let $p$ and $t$ be lists over a type with a lawful
Boolean equality, and let $Z$ be the Z-array computed by the Z-algorithm on the concatenation
$p t$, a word of length $|p| + |t|$. For every offset $k < |t|$, the pattern $p$ matches $t$ at
$k$ if and only if $|p| \le Z_{|p| + k}$. No separator is placed between $p$ and $t$, so
$Z_{|p| + k}$ may exceed $|p|$.
