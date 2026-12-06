# Clustering coefficient of ring lattices and Watts–Strogatz graphs

For integers $k \ge 1$ and $n > 3k$, the $2k$-regular ring lattice $C(n, 2k)$ has exact local clustering coefficient and global transitivity $C(0) = \frac{3(k - 1)}{2(2k - 1)}$. Under Watts–Strogatz rewiring with fixed $k \ge 1$ and $p \in [0, 1]$, the ratio of expected triangles to expected connected triples converges to $\frac{3(k - 1)(1 - p)^3}{2(2k - 1) + p(2 - p)}$.

## Statement

Let $k \ge 1$ and $n > 3k$ be integers, and let $p \in [0, 1]$.

1. (**Exact ring-lattice clustering.**) In $C(n, 2k)$, every vertex $v$ has degree $2k$, its neighborhood induces exactly $\frac{3}{2} k(k - 1)$ edges, and both its local clustering coefficient $C_v$ and the graph's global transitivity $C = 3 \times (\text{triangles}) / (\text{connected triples})$ equal

    $$
    C(0) = \frac{3(k - 1)}{2(2k - 1)} = \frac{3(K - 2)}{4(K - 1)} \qquad (K = 2k).
    $$

    In particular, $C(0) = 0$ for $k = 1$ and $C(0) \to 3/4$ as $k \to \infty$. The bound $n > 3k$ matters: for instance, $C(5, 4) = K_5$ has $C(0) = 1 > 1/2$.

2. (**Watts–Strogatz clustering, Barrat–Weigt.**) In $\mathrm{WS}(n, 2k, p)$ with fixed $k \ge 1$ and $p \in [0, 1]$, Barrat and Weigt's clustering coefficient $\tilde{C}(p)$ (the ratio of the mean number of triangles to the mean number of connected triples) satisfies

    $$
    \tilde{C}(p) = \frac{3(k - 1)(1 - p)^3}{2(2k - 1)} = C(0)(1 - p)^3,
    $$

    with corrections of order $1/n$.

3. (**Newman–Watts shortcut transitivity.**) If instead $M \sim \mathrm{Bin}(kn, p)$ independent random shortcuts are added to $C(n, 2k)$ without deleting lattice edges, the limiting global transitivity is

    $$
    C_{\mathrm{NW}}(p) = \frac{3(k - 1)}{2(2k - 1) + 4kp(p + 2)}.
    $$

## Proof idea

For $n > 3k$, two neighbors $v + a$ and $v + b$ ($-k \le a < b \le k$, $a, b \ne 0$) are adjacent in $C(n, 2k)$ if and only if $b - a \le k$, because $n - (b - a) \ge n - 2k > k$. Counting pairs gives $\binom{k}{2}$ with $a, b > 0$, $\binom{k}{2}$ with $a, b < 0$, and $\sum_{d=2}^k (d - 1) = \binom{k}{2}$ with $a < 0 < b$, totaling $\frac{3}{2} k(k - 1)$ edges among $\binom{2k}{2} = k(2k - 1)$ neighbor pairs. Under Watts–Strogatz rewiring, each original lattice triangle survives with probability $(1 - p)^3$, while triangles using at least one rewired edge contribute $O(1)$ total expectation. Each vertex retains its $k$ clockwise half-edges, retains $\mathrm{Bin}(k, 1 - p)$ counterclockwise edges, and receives $\mathrm{Bin}(kn - k, p/(n - O(1))) \approx \mathrm{Poi}(kp)$ incoming rewired edges, giving $\mathbb{E}[d_v] = 2k$ and $\operatorname{Var}(d_v) = kp(2 - p) + O(1/n)$, hence

$$
\mathbb{E}\!\left[\binom{d_v}{2}\right] = k(2k - 1) + \frac{1}{2} kp(2 - p) + O\!\left(\frac{1}{n}\right).
$$

The Newman–Watts formula follows identically from $d_v \approx 2k + \mathrm{Poi}(2kp)$.

## Depends on

- [Watts–Strogatz small-world network model](watts-strogatz-small-world-model.md)
- [Local clustering coefficient](../local-clustering-coefficient.md)

## Proof depends on

- [Watts–Strogatz small-world network model](watts-strogatz-small-world-model.md)
- [Local clustering coefficient](../local-clustering-coefficient.md)

## Expansion

Derived here, not stated by the cited sources: for $2k < n \le 3k$, wrap-around edges connect neighbors on opposite sides of $v$ and strictly increase $C(0)$, so the bound $n > 3k$ is necessary. In $\mathrm{WS}(n, 2k, p)$, the expected number of triangles is $\frac{1}{2} n k(k - 1)(1 - p)^3 + O(1)$ and the expected number of connected triples is $n\bigl(k(2k - 1) + \frac{1}{2} kp(2 - p)\bigr) + O(1)$, from $\operatorname{Var}(d_v) = kp(2 - p) + O(1/n)$, so the global transitivity is

$$
C_{\mathrm{WS}}(p) = \frac{3(k - 1)(1 - p)^3}{2(2k - 1) + p(2 - p)} + O\!\left(\frac{1}{n}\right) \qquad (n \to \infty),
$$

which agrees with $\tilde{C}(p)$ to relative error $O(1/k)$ for large $k$.

## Sources

- A. Barrat and M. Weigt, ["On the properties of small-world network models"](https://doi.org/10.1007/s100510050067), *The European Physical Journal B* 13 (2000), 547–560, Section 3, Equations (3)–(5).
- M. E. J. Newman, [*Networks: An Introduction*](https://doi.org/10.1093/acprof:oso/9780199206650.001.0001), Oxford University Press, 2010, Section 15.1, Equations (15.7)–(15.10).
- D. J. Watts and S. H. Strogatz, ["Collective dynamics of 'small-world' networks"](https://doi.org/10.1038/30918), *Nature* 393 (1998), 440–442.
