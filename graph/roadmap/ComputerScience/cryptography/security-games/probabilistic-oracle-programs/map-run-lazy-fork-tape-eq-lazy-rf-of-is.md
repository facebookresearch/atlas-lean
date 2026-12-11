# Both runs are runs against the lazy random oracle

Let `c` make at most `q` queries along
every path and let `n + q ≤ Q`. For a fixed position `p`, the run on the rerun's tape
`forkTape p t t'` (independent uniform tapes `t` and `t'`), from counter `n` with the table `T`,
has the output distribution of `c` run against the lazy random function from `T`, as the run on
`t` has (`OracleComp.map_runLazy`).
