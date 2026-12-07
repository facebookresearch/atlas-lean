# Integer element distinctness needs `Ω(n log n)` tests

For every order `d ≥ 1` there are
a real `c > 0` and a natural `N₀` such that for every `n ≥ N₀` with `n ≥ 1`, every algebraic
decision tree of order `d` on `n` real coordinates that decides integer element distinctness
has height at least `c * n * Real.log n`.

## Sources

- A. Lubiw and A. Rácz, "A lower bound for the integer element distinctness problem", Information and Computation 94(1) (1991), 83–92, Theorem 1 (p. 84), <https://doi.org/10.1016/0890-5401(91)90034-Y>.
