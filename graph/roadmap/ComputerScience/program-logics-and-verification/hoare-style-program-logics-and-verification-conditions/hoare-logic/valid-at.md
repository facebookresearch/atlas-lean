# Valid At

Partial correctness at depth `n`: a triple `⟨P, c, Q⟩` is valid at depth `n` when, for every
auxiliary value `z` and all states `s` and `t`, if `P z s` holds and `ExecAt body n c s t`, then
`Q z t` holds.
