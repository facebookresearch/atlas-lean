# Bounded pair intersections force a large union

In a finite list of finite sets,
write $u$ for union size, $m$ for total size before deduplication and $p$ for the sum of
intersection sizes over pairs of different list positions. If $p\le Cm$ for a natural
number $C$, then $m\le(2C+1)u$. In particular $m\le4Cu$ when $C\ge1$. The first inequality
also covers $C=0$, including empty families.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, Claim 18.34, pp. 376–377, <https://theory.cs.princeton.edu/complexity/book.pdf>, for the factor $4C$ when $C>0$. The sharper $2C+1$ bound is proved here.
