# Clocked run of a reset-enable register

The word stored at step `n`, starting from the
word `q₀` at step `0`: when the step from `n` to `n + 1` is a rising edge of `clock`, the word at
`n + 1` is `next` applied to the word at `n` and to `reset`, `enable` and `data` sampled at
`n + 1`; otherwise the word at `n + 1` is the word at `n`.
