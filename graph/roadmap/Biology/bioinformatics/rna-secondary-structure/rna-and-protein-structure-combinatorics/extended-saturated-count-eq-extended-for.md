# Enumeration of saturated extended 2-regular simple stacks

For natural numbers
`n` and `k` with $n \ge 6$ and $k \ge 3$, the number of saturated extended 2-regular simple stacks
on $[n]$ with $k$ arcs is

$$ELO(n, k) = \sum_{t=1}^{k+1}\sum_{i=1}^{4}\binom{k+1}{t}\binom{2t+k}{t-1}
\binom{t}{n-2k-2-t+i}P_i(k,t),$$

with the rational functions $P_1, \dots, P_4$ of `extendedP1`, ..., `extendedP4` and
$\binom{t}{n-2k-2-t+i} = 0$ when $n - 2k - 2 - t + i < 0$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1, equation (1.3).
