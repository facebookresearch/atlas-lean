# Selected Rule

The production that the queued symbol `[βα]` selects at the nonterminal `n`. Here `β` is
a bond part, `α` an atom spelling of type `t` with budget `ℓ = ν(t)`, `α̃` its rendering
(`renderAtom`) and `X_k` the continuation (`X_0` is the empty word). At the start symbol `S`
the production is `S → α̃ X_ℓ`. At `X_i` (`n = some j`, `i = j + 1`) it is
`X_i → β↓(d₀) α̃ X_{ℓ−d₀}` with `d₀ = min(ℓ, i, d(β))` when `ℓ > 0`, and `X_i → ε` when
`ℓ = 0`; `β↓(d₀)` is `BondPart.demote β d₀`.
