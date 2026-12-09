# A successful fork comes from two runs that share their past

If the forking algorithm
returns `some (p, y, y')`, there are coins `s` in the support of `X` and tapes `t` and `t'` with
`t p ≠ t' p` such that the run of `A` on `t` outputs `(p, y)`, the run on `forkTape p t t'` outputs
`(p, y')`, and both runs ask the same fresh query `x` at counter `p`.
