# Grundy value zero characterizes P-positions in Maximum Nim

For any rule function $f : \mathbb{N} \to \mathbb{N}$ and every pile size $x \in \mathbb{N}$, the Grundy number of $x$ in Maximum Nim with rule function $f$
is $0$ if and only if $x$ is a P-position (a previous-player win under normal play) of that game. From a pile of size $x$, a move removes between $1$ and $\min(f(x), x)$ stones.

## Sources

- Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*, INTEGERS 24 (2024), Article G5, Theorem 1.

The source states this for $f(x) = \lfloor x / k \rfloor$ with $k \ge 2$; the case of an arbitrary rule function $f$ is derived here.
