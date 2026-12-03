# The query-index lemma: the two runs agree until the forked query

Suppose the run of `c`
on the tape `t`, from counter `n` with the table `T`, reaches counter `p` with the table `T'` and
asks there a query `x` that `T'` does not record. Then the run on `t` and the run on the rerun's
tape `forkTape p t t'` both pass through this state: they answer `x` with `t p` and with `t' p`,
record the answer, and continue from counter `p + 1` on the tapes `t` and `t'`.
