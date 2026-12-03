# Greedy successive minima exist

For a real positive definite `g × g` matrix `Y` there
are integral vectors `v₁, …, v_g` such that each `v_k` minimizes `Q(x) = ᵗx Y x` over the
integral vectors outside `span_ℝ(v₁, …, v_{k-1})` (`Matrix.IsGreedyMinima`).

The set of integral vectors outside a proper subspace contains a standard basis vector `e_j`,
and meets the set `{Q ≤ Q(e_j)}` in a finite set, so it has a minimizer of `Q`.

## Sources

- O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv University, Fall 2004, Lecture 1, §3, Definition 7, p. 5, and Claim 7, p. 6 (a greedy variant).
