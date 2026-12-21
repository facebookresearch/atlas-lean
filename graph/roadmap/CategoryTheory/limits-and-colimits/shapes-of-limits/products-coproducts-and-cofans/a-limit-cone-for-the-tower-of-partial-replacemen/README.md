# A limit cone for the tower of partial replacements

Let $C$ have countable products. Given two sequences $(M_n)$ and $(N_n)$ of objects and arrows $f_n:M_n\to N_n$, form the tower whose stage $m$ is the product with factor $M_n$ for $n<m$ and $N_n$ otherwise. The map from stage $m+1$ to stage $m$ acts by $f_m$ in coordinate $m$ and by identities elsewhere. The cone with vertex $\prod_n M_n$, projecting to stage $m$ by the identities for $n<m$ and the $f_n$ for $n\ge m$, is a limit cone.

## Idea

To recover coordinate $M_n$ from a compatible cone, use stage $n+1$: it is the first stage where that coordinate is no longer an $N_n$. Compatibility makes every later stage give the same map.

## Statements

- [A limit cone for the tower of partial replacements](statement.md) — `CategoryTheory.Limits.SequentialProduct.isLimit`.
