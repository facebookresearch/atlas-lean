# Pattern-count probabilities as pencil coefficients

Let `M` be a deterministic automaton
over a finite alphabet, with finitely many states, recognizing `A* W` and non `m`-ambiguous. For a
starting function `μ`, transition weights `π`, `ℓ ≥ m` and `k : ℕ`, `P(N_ℓ = k) = u ⬝ F_k(ℓ - m)`,
where `F_k(i) = [yᵏ] (P + y Q)ⁱ 𝟏`, `u(q)` is the total `μ`-weight of the words of length `m` that
reach `q`, and `P`, `Q` are the non-counting and counting parts of the transition matrix of `π`.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 2.3, Corollary 6, Eq. (2).
