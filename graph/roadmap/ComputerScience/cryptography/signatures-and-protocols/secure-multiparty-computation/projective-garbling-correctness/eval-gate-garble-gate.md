# Selected-row correctness

Let $f$ be a binary Boolean gate function with clear input bits
$a$ and $b$. In the table obtained by garbling $f$, the pointers of the active labels for $a$
and $b$ select one row. Decrypting that row with the keys in those labels returns the complete
output label for $f(a,b)$. This holds for every choice of wire coins and every row cipher that
recovers the encrypted label when given the same two keys.

## Sources

- derived here.
