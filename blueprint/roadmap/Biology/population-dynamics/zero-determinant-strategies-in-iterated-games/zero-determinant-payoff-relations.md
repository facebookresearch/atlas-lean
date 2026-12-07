# Payoff relations enforced by zero-determinant strategies in multiplayer social dilemmas

Let `n ≥ 2` players play the iterated game with stage payoffs `a j` for a cooperator and `b j` for
a defector when `j` co-players cooperate, and write `π_k(N)` for player `k`'s mean payoff over the
first `N` rounds (`meanPayoff`) and `π_{-i}(N) = (∑_{k ≠ i} π_k(N)) / (n - 1)`.

1. If `p` is a zero-determinant strategy with baseline `l`, slope `s` and convergence factor `φ`
  (`IsZeroDeterminant`), player `i` uses it (`IsMemoryOne`) and the other players use any
  behaviour strategies, then `|π_{-i}(N) - (s π_i(N) + (1 - s) l)| ≤ 1 / (|φ| N)` for every
  `N ≥ 1`; and if every `π_k(N)` converges to some `π_k`, then
  `(∑_{k ≠ i} π_k) / (n - 1) = s π_i + (1 - s) l`.
2. If every player `k` uses a zero-determinant strategy with the same baseline `l` and slope
  `s`, where `s ≠ 1` and `(n - 1) s ≠ -1`, and every `π_k(N)` converges to some `π_k`, then
  every `π_k` is `l`. If every player uses the same zero-determinant strategy `p`, with
  baseline `l` and slope `s ≠ 1`, from the second round on, and cooperates in the first round
  with the same probability `p₀` (`memoryOne`), then every `π_k(N)` converges to `l`.
3. In the linear public goods game, `a j = r c (j + 1) / n - c` and `b j = r c j / n` with
  `c > 0` and `r > 1`: the payoffs form a social dilemma (`IsSocialDilemma`); proportional
  Tit-for-Tat, `p_{C,j} = p_{D,j} = j / (n - 1)`, is a zero-determinant strategy with slope `1`,
  convergence factor `1 / c` and any baseline, and if player `i` uses it and every `π_k(N)`
  converges to some `π_k`, then `(∑_{k ≠ i} π_k) / (n - 1) = π_i`; under the same convergence,
  a player using a zero-determinant strategy with baseline `0` and slope `0 < s < 1` has
  `π_i ≥ (∑_{k ≠ i} π_k) / (n - 1)`, and one using a zero-determinant strategy with baseline
  `r c - c` and slope `0 < s < 1` has `π_i ≤ (∑_{k ≠ i} π_k) / (n - 1)`; and ALLD (all
  entries `0`) and ALLC (all entries `1`) are zero-determinant strategies with slope
  `((n - 1) r - n) / ((n - 1) r)`, convergence factor `(n - 1) r / (c n (r - 1))` and baselines
  `0` and `r c - c`.

## Sources

- C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, J. Theor. Biol. 374 (2015), 115–124, Section 2.2, Eqs. (1)–(2) and Table 2; C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014), 16425–16430, Eqs. 1–5 and 7.
