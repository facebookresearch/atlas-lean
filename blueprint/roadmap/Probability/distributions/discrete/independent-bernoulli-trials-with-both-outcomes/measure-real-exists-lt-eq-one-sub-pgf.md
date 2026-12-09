# At least one success among a random number of trials

Let `P` be a probability measure,
let `ξ₀, ξ₁, …` be independent measurable random variables with values in `Bool` (the trials),
each `true` (a success) with probability `p`, and let `K` be a measurable random variable with
values in `ℕ` (the number of trials), independent of the whole sequence `(ξ i)`. Then a success
occurs among the first `K` trials with probability `1 - G_K(1 - p)`, where
`G_K(s) = E[s^K]` is the probability generating function of `K` (`pgf`).
