# KMP search returns the first occurrence

For lists $p$ and $t$ over a type with a lawful
Boolean equality and decidable equality, the value returned by KMP search for $p$ in $t$ is the
first entry of the list of occurrences of $p$ in $t$: the least offset at which $p$ occurs in
$t$, or no offset when $p$ does not occur in $t$. For the empty pattern it is the offset $0$.
