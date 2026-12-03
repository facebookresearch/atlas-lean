# Minkowski's second theorem, weak form

**Minkowski's second theorem, weak form**, for a positive definite form on `ℤ^g`. Let `Y` be a
real symmetric positive definite `g × g` matrix, `Q(x) = ᵗx Y x`, and `v₁, …, v_g` greedy
successive minima vectors of `Q` (`Matrix.IsGreedyMinima`), with `λ_k = Q(v_k)`. Then

$$\lambda_1 \lambda_2 \cdots \lambda_g \le g^g \det Y.$$

This is Regev's Theorem 3, `(∏ λ_i(Λ)) ^ (1/n) ≤ √n (det Λ) ^ (1/n)`, squared, for the lattice
`ℤ^g` with the norm `√Q`, with the greedy minima in place of the successive minima.

The proof applies Minkowski's convex body theorem to the open box `|c_i(x)| < √(λ_i / g)` in the
coordinates `c_i` along the Gram–Schmidt orthonormalization of the `v_i` for the form `Q`.

## Sources

- O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv University, Fall 2004, Lecture 1, §3, Theorem 3 (Minkowski's second theorem), p. 8, proof pp. 8–9; Theorem 9 and Claim 1, p. 7.
