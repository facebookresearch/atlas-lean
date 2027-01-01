# McClelland's bounds on graph energy

Let `G` be a finite simple graph with `n` vertices,
`m` edges, adjacency matrix `A`, and energy `E(G) = ∑ v, |λ v|`. Then

$$\sqrt{2m + n(n - 1)\,|\det A|^{2/n}} \le E(G) \le \sqrt{2mn},$$

where `|\det A|^{2/n}` is a real power (read as `1` when `n = 0`). Equality holds in the upper
bound iff `m = 0` or `G` is 1-regular, and in the lower bound iff `n ≤ 2`, `m = 0`, or `G` is
1-regular.
