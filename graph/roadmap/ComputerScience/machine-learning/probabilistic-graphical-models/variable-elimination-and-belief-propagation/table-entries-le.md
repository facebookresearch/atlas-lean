# Bucket elimination uses $O((|F| + n) k^{w^* + 1})$ table entries

**Bucket elimination uses $O((|F| + n) k^{w^* + 1})$ table entries.** Let $F$ be a list of
factors over $n$ variables whose domains have at most $k \ge 1$ values each, and let $w^*$ be the
induced width of an ordering for the primal graph of $F$. Counting assignments to the declared
scopes of the factors of $F$ and of the messages of all buckets gives, in total, at most
$(|F| + n) k^{w^* + 1}$ entries; for well-scoped factors, these counts are their table entries.
