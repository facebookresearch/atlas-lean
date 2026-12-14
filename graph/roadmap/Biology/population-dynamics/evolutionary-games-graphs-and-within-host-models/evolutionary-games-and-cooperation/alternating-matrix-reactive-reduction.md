# Reactive best responses in the alternating donation game

Let `0 < c < b`. Strategies
are real vectors `p = (p_CC, p_CD, p_DC, p_DD)`, indexed `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`
with the player's own last move first: memory-one strategies have every entry in `[0, 1]`
(`IsStrategy`), fully stochastic ones every entry in `(0, 1)`; `p` is reactive if
`p_CC = p_DC` and `p_CD = p_DD`, deterministic if every entry is `0` or `1`, and
`p_ε = (1 - ε) p + ε (1 - p)` entrywise. A stationary distribution of
`M_A(p, q) = alternatingMatrix p q` is a probability vector `v` with `v M_A = v`
(`IsStationary`). Player 1's payoff from it is
`π₁(v) = v ⬝ᵥ payoffX (b - c) (-c) b 0 = (v_CC + v_DC) b - (v_CC + v_CD) c` and player 2's is
`π₂(v) = v ⬝ᵥ payoffY (b - c) (-c) b 0 = (v_CC + v_CD) b - (v_CC + v_DC) c`.

1. If `p` and `q` are fully stochastic, `M_A(p, q)` has exactly one stationary distribution; so
   does `M_A(p_ε, q_ε)` for memory-one `p`, `q` and `0 < ε < 1`.
2. For `p = q =` TFT `(1, 0, 1, 0)`, both `(1, 0, 0, 0)` and `(0, 0, 0, 1)` are stationary
   distributions of `M_A(p, q)`, with payoffs `π₁ = π₂ = b - c ≠ 0` and `π₁ = π₂ = 0`.
3. For memory-one `p`, `q` and every stationary distribution `v` of `M_A(p, q)`, there is a
   reactive memory-one `p̃` such that `v` is a stationary distribution of `M_A(p̃, q)`, so the
   payoffs computed from `v` are the same; if `p` and `q` are fully stochastic, there is such a
   `p̃` that is fully stochastic, and `v` is the only stationary distribution of `M_A(p̃, q)`.
4. For memory-one `q`, reactive memory-one `p` and every stationary distribution `v` of
   `M_A(p, q)`, there are a deterministic reactive `d` and a stationary distribution `v'` of
   `M_A(d, q)` with `π₁(v) ≤ π₁(v')`; if `M_A(p, q)` has exactly one stationary distribution,
   such a `d` exists for which `M_A(d, q)` has exactly one.
5. For memory-one `q` there are `d` among ALLD `(0, 0, 0, 0)`, ALLC `(1, 1, 1, 1)`, TFT
   `(1, 0, 1, 0)` and ATFT `(0, 1, 0, 1)` and a stationary distribution `v'` of `M_A(d, q)` with
   `π₁(v) ≤ π₁(v')` for every memory-one `p` and every stationary distribution `v` of
   `M_A(p, q)`.
6. For memory-one `q` and every stationary distribution `w` of `M_A(q, q)`: `π₁(v) ≤ π₁(w)` for
   every memory-one `p` and every stationary distribution `v` of `M_A(p, q)` if and only if
   `π₁(v) ≤ π₁(w)` for every `p` among ALLD, ALLC, TFT and ATFT and every stationary
   distribution `v` of `M_A(p, q)`.

Where `M_A(p, q)` has several stationary distributions, items 4–6 compare the payoffs of all of
them.

## Sources

- P. S. Park, M. A. Nowak and C. Hilbe, "Cooperation in alternating interactions with memory constraints", Nature Communications 13 (2022), 737: Methods, Eqs. 8–9 and "Calculation of payoffs" (item 1), Supplementary Note 1 (item 2), Supplementary Note 2, Proposition 1 (item 3), Lemma 1 and Proposition 3 (item 4), the remark after Proposition 3 (item 5) and Theorem 1 (item 6), stated there for payoffs that are well defined, and for error rates `0 < ε < 1/2`. The case of several stationary distributions in items 4–6, the second halves of items 3 and 4, the error rates `1/2 ≤ ε < 1` in item 1 and the existence of a best response in item 5 are derived here.
