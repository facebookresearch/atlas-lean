# A nonpositive simplex diagonal gives a minimax strategy

If F:R^n×R^n→R is bilinear, n≥1, and F(λ,λ)≤0 for λ∈Δ_n, there is λ0∈Δ_n with F(λ0,µ)≤0 for every µ∈Δ_n.

## Proof sketch

Apply the matrix minimax theorem with the first argument minimizing and the second maximizing (transpose the payoff matrix to match the canonical row-max convention). Then min_λ max_µ F(λ,µ)=max_µ min_λ F(λ,µ)≤max_µ F(µ,µ)≤0. The finite simplex is compact and the continuous extremal function attains its minimum, giving λ0.

## Depends on

- [The probability simplex](../../../convex-analysis-and-variations/mirror-descent/simplex.md)

## Proof depends on

- [Von Neumann's minimax theorem](../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Problem31(A4), printed p.483; finite minimax route in Problem30(C)–(D).
