# KMP search finds the first occurrence within $2|p| + 2|t|$ comparisons

For lists $p$ and
$t$ over a type with a lawful Boolean equality and decidable equality, KMP search for $p$ in $t$
returns the first entry of the list of occurrences of $p$ in $t$ and makes at most
$2|p| + 2|t|$ symbol comparisons in total, those made while building the prefix table
included.
