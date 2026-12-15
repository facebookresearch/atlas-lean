# One forking experiment

Run `A` on coins `s` with the tape `t`. If it outputs a position
`p` and an output `y`, rerun it on the same coins with the tape `forkTape p t t'`. The experiment
succeeds, with result `some (p, y, y')`, when the query of the first run at counter `p` was fresh,
the rerun outputs the same position `p` and an output `y'`, and the forked query got a new answer,
`t p ≠ t' p`; otherwise the result is `none`.
