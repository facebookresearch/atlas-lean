# Payoff set of a finite game

For `m` moves and a winning function
`W : (Fin m → ℕ) → Bool` (`true` = A wins, `false` = B wins), the Gale–Stewart payoff set
`S_W = { s ∈ ℕ^ℕ : W(s 0, …, s (m - 1)) = A }`: the plays whose first `m` moves make `W`
return `true`.
