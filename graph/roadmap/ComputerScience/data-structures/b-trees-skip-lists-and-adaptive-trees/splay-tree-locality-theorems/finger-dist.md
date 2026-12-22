# Finger distance

Let $s$ be a finite subset of a linearly ordered key type, and let $f$ and $y$ be keys of that type. The finger distance $d(f,y)$ measured on $s$ is $0$ if $f=y$. Otherwise it is one plus the number of keys of $s$ strictly between $f$ and $y$, in either order. The definition also applies when either endpoint is not in $s$ or when $s$ is empty.

For $s = \{1, \dots, n\}$ with both endpoints in $s$, see [Finger distance on consecutive natural keys](finger-dist-icc.md).

## Sources

- D. D. Sleator and R. E. Tarjan, "Self-Adjusting Binary Search Trees", Journal of the ACM 32(3), 1985.
