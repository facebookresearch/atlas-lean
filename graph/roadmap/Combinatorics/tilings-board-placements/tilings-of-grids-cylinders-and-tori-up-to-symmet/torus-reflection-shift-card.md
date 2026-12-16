# Fixed tilings for a single reflected torus shift

Let $n$ and $m$ be positive integers, let
$T$ be a finite set of tiles and let $\sigma$ be a permutation of $T$ with $\sigma^2 = 1$. Let $(a,
b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, let $d$ be the additive order of $b$, and suppose that the
map $x \mapsto -1 - x - a$ of $\mathbb{Z}/n$ fixes exactly $k$ points. Then the number of tilings $F
: \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1 - x - a, y + b) = \sigma(F(x, y))$ for every
cell $(x, y)$ is $|T|^{(n-k)m/\operatorname{lcm}(2, d)} \, t_d^{km/d}$, where $t_d$ is the number of
tiles fixed by $\sigma^d$.

If the horizontal map
`x ↦ -1 - x - a` fixes `k` columns and the vertical shift `b` has order `d`, the fixed columns
contribute `k * m / d` cycles of length `d`, whose design must be fixed by `σ ^ d`.
The remaining columns are exchanged in pairs, giving `(n - k) * m / lcm 2 d` cycles of even
length, on which any design can be chosen when `σ ^ 2 = 1`.
This is the per-shift count in Kagey and Keehn, Theorem 36.
