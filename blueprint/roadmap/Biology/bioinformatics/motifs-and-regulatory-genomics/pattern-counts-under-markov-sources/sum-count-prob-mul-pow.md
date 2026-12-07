# Generating function of the pattern count

Let `M` be a deterministic automaton over a finite
alphabet, with finitely many states, recognizing `A* W` and non `m`-ambiguous. For a starting
function `μ`, transition weights `π` and `ℓ ≥ m`, `∑_{n ≤ ℓ} P(N_ℓ = n) yⁿ = u (P + y Q)^{ℓ - m} 𝟏`,
where `P(N_ℓ = n) = countProb μ π W ℓ n`, `u(q)` is the total `μ`-weight of the words of length `m`
that reach the state `q`, and `P`, `Q` are the non-counting and counting parts of the transition
matrix of `π`.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 2.3, Corollary 6, Eq. (2).
