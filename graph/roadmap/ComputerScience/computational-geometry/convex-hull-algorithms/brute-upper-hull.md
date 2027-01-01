# Brute-force upper hull

Returns a list and a count of orientation tests. The empty list
and lists of one or two points are returned unchanged, with count $0$. For three points
$a, b, c$, in this order, it performs one orientation test and returns $[a, b, c]$ if
`planarTurn a b c < 0` (for $x$-sorted input: if $b$ lies strictly above the chord $ac$) and
$[a, c]$ otherwise, with count $1$. Lists of four or more points return the empty list with
count $0$; the recursion calls it only on at most three points.
