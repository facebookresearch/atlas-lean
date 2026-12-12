# Valid

Partial correctness: a triple `⟨P, c, Q⟩` is valid when, for every auxiliary value `z` and all
states `s` and `t`, if `P z s` holds and `c`, run with procedure body `body`, can terminate in `t`
from `s`, then `Q z t` holds.
