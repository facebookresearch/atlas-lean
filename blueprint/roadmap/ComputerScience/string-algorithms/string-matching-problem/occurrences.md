# Occurrences of a pattern in a text

For lists $p$ (the pattern) and $t$ (the text) over a
type with decidable equality, the occurrences of $p$ in $t$ are the offsets $k = 0, 1, \dots, |t|$
at which $p$ matches $t$, that is, at which $p$ is a prefix of the list obtained from $t$ by
dropping its first $k$ entries, listed in increasing order. Overlapping occurrences are all
listed, and the empty pattern occurs at every offset $0, 1, \dots, |t|$.
