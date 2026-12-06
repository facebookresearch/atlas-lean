# Akin's lemma for iterated multiplayer dilemmas

If player `i` uses the memory-one strategy
`p` (`IsMemoryOne i p (σ i)`) and the other players use any behaviour strategies, then for every
`N`, `|∑_{t < N} ∑_x v_t(x) (p_{S,j} - p^Rep_{S,j})| ≤ 1`. Here `v_t = outcomeDist σ t` is the
distribution of the round-`t` profile `x`, `S = x i` (`true` for `C`) and `j` are player `i`'s
action and her number of cooperating co-players in `x`, `p_{S,j}` is `p S j`, and `p^Rep_{S,j}`
is `1` for `S = C` and `0` for `S = D`.

## Sources

- C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl. Acad. Sci. USA 111 (2014), 16425–16430, "Memory-One Strategies and Akin's Lemma": the bound in the derivation of Eq. 1 (the summed identity divided by the number of rounds has absolute value at most one over that number); the authors call Eq. 1 Akin's lemma after E. Akin, who first highlighted it for the pairwise prisoner's dilemma.
