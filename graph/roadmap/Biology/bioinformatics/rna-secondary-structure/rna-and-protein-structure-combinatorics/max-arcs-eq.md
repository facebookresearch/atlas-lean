# Formula for the largest number of arcs of a regular simple stack

For natural numbers
`m` and `n` with $m \ge 1$, `maxArcs m n = (n + 1 - m) / 2`, that is, the largest number of arcs
of an $m$-regular simple stack on $[n]$ is $\lfloor (n + 1 - m) / 2 \rfloor$ (with
natural-number subtraction, so $0$ when $n + 1 < m$); the nested pairs $(i, n - 1 - i)$,
$0 \le i < \lfloor (n + 1 - m) / 2 \rfloor$, attain it.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 3 (remark after the proof of Theorem 2: at most $\lfloor (n - m + 1)/2 \rfloor$ arcs).
