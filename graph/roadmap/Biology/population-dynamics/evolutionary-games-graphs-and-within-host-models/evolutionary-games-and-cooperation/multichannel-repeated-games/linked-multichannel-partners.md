# Linked and unlinked partners in multichannel donation games

Two players play `m`
donation games in parallel; in game `k` cooperation costs `c k > 0` and gives the co-player
`b k > c k`. Strategies of any complexity are behaviour strategies (`Strategy m`), errors flip
each intended action with probability `ε` (`withErrors`), payoffs are sums over the games of the
payoffs averaged over the rounds, and a partner (`IsPartner`) is a Nash equilibrium against every
strategy in the limit of rare errors (`IsNash`) that is self-cooperative in every game
(`IsSelfCooperative`). A linked reactive strategy `p ∈ 𝓡_L` is `reactive p p₀`, where `p k a ∈
[0, 1]` is the cooperation probability in game `k` after the co-player's action profile `a`
(`a k = true` is `C`) and `p₀` is any first move; an unlinked one `q ∈ 𝓡_U`, with `q k x` the
cooperation probability in game `k` after the co-player's action `x` in game `k`, is
`reactive (fun k a => q k (a k)) p₀`. Write `e_k a = 1` if `a k = true` and `e_k a = 0`
otherwise.

1. A self-cooperative `p ∈ 𝓡_L` is a partner if and only if
   `∑ k, c k (1 - e_k a) ≤ ∑ k, b k (1 - p k a)` for every profile `a`.
2. A self-cooperative `q ∈ 𝓡_U` is a partner if and only if `q k D ≤ 1 - c k / b k` in every
   game `k`.
3. For `m = 2`, with the games numbered `0` and `1` and `XY` the profile with the co-player's
   action `X` in game `0` and `Y` in game `1`, a self-cooperative `p ∈ 𝓡_L` is a partner if and
   only if `p 0 CC = p 1 CC = 1`,
   `(b 0 * p 0 DC + b 1 * p 1 DC) / (b 0 + b 1) ≤ 1 - c 0 / (b 0 + b 1)`,
   `(b 0 * p 0 CD + b 1 * p 1 CD) / (b 0 + b 1) ≤ 1 - c 1 / (b 0 + b 1)` and
   `(b 0 * p 0 DD + b 1 * p 1 DD) / (b 0 + b 1) ≤ 1 - (c 0 + c 1) / (b 0 + b 1)`.
4. Through `q ↦ fun k a => q k (a k)`, `𝓡_U` is a proper subset of `𝓡_L` if and only if
   `m ≥ 2`, and for `m ≤ 1` the two sets coincide.
5. For `m ≥ 2`, the linked partners strictly include the unlinked ones: the image of the
   unlinked strategies that are partners for every first move is a proper subset of the linked
   strategies that are partners for every first move. Moreover some such linked partner
   cooperates in game `0`, after the profile in which the co-player defected in game `0` only,
   with probability above `1 - c 0 / b 0`, the bound of item 2 for unlinked partners, while it
   cooperates in game `1` after that profile with probability less than `1`.
6. If a linked partner cooperates in game `k`, after a profile `a` with `a k = D`, with
   probability above `1 - c k / b k`, then it cooperates with probability less than `1` in some
   other game after `a`.

## Sources

- K. Donahue, O. P. Hauser, M. A. Nowak and C. Hilbe, "Evolving cooperation in multichannel games", Nature Communications 11 (2020), 3885: Methods, "Analytical results for reactive strategies", the characterizations of partners in `𝓡_L` and in `𝓡_U` (items 1–2); Results, "Characterization of partners, semi-partners, and defectors", Eqs. (4)–(5) and the discussion after them, and Supplementary Note 3, Propositions 1 and 4, Eq. (28) and the remarks after Proposition 4 (items 1–3, 5–6); Methods, Eqs. (6)–(7), and Supplementary Note 2, Eqs. (4)–(9) and the first example after Eq. (6) (item 4). The proofs follow Supplementary Note 5, which proves Propositions 1 and 4 with Akin's lemma. The handling of errors and averages in the limit, items 4–6 in this form and the explicit forgiving partner of item 5 are derived here.
