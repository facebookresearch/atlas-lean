# Present clones before each event

For a mutation tree `T`, fitnesses `F`, `ε` with
`0 < ε < 1`, event times `t`, a compatible order `μ` and a time `s`: for every `k ≤ n` and every
node `j` with `μ j ≤ k`, `0 < (run T F ε t ((orderedEvents μ).take k) (Pi.single 0 1, s)).1 j`.
