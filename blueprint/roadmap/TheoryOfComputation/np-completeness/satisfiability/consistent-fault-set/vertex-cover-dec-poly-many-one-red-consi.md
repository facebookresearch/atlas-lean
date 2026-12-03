# VERTEX COVER reduces to CONSISTENT FAULT SET

The reduction is polynomial-time and
preserves the decision on every bit string.

An instance of VERTEX COVER with a graph on `n` vertices and a bound `k` with `1 ≤ k ≤ n` maps to
the system on the units `Fin n` with the two tests `((u, v), true)` and `((v, u), true)` for every
edge `uv`, and bound `t = k`. With every outcome `1`, a set of units is a consistent fault set
exactly when it is a vertex cover, and for `k ≤ n` a graph has a vertex cover of exactly `k`
vertices exactly when it has one of at most `k`. Every other bit string, including an instance
with `k = 0` or `k > n`, maps to a fixed yes-instance or a fixed no-instance according to its
answer, which is decided in polynomial time.

For the underlying NP-hardness result: Fujiwara and Kinoshita (1978), Problem 1 and Theorem 1;
Maheshwari and Hakimi (1976). VERTEX COVER is NP-complete by Karp, *Reducibility among
combinatorial problems* (1972), Main Theorem (NODE COVER).
