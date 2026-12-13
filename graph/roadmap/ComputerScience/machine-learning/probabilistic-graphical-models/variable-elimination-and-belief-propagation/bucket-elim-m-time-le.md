# Bucket elimination uses $O((|F| + n) k^{w^* + 1})$ semiring operations

**Bucket elimination uses $O((|F| + n) k^{w^* + 1})$ semiring operations.** Let $F$ be a list
of factors over $n$ variables whose domains have at most $k$ values each, and let $w^*$ be the
induced width of an ordering for the primal graph of $F$. For every assignment $x$, the cost of
timed bucket elimination along the ordering is at most
$(|F| + 2n) k^{w^* + 1} + (|F| + n)$. The simplified $O((|F| + n) k^{w^* + 1})$ reading is for
$1 \le k$; the displayed bound, with its additive term, is the general statement. Source: Dechter
(1999), Theorem 4 (p. 61), made precise under
the cost model of this file.
