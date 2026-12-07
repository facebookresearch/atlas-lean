# Rewinding lemma for challenge laws with bounded atoms

The first stage samples a
shared state from `X`, the challenge has the state-dependent law `C s`, and the second stage
samples an answer from `answer s t`. A run succeeds when `ok s t a` is true. If every atom of
`C s` has mass at most `κ` for each state, the one-run success probability `ε` and the probability
`δ` of two successful runs with distinct challenges satisfy `ε ^ 2 - κ * ε ≤ δ` and
`ε ≤ κ + Real.sqrt δ`. The two runs are independent conditional on the shared state; each
samples its own challenge and a fresh answer conditional on that challenge.

For uniform challenges, `κ = 1 / Fintype.card T` gives `ε ^ 2 - ε / Fintype.card T ≤ δ`.
The atom bound is assumed conditionally on each state. As in the discrete framework, the state
and answer laws are arbitrary `PMF`s; only the challenge type is required to be finite.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, §19.1, Lemma 19.2 and Exercise 19.5(a), extended to state-dependent challenge laws by the bounded-atom conditioning argument. The uniform deterministic case is `Cslib.Crypto.Framework.sq_sub_div_card_le_winProb_rewind`.
