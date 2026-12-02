# Series pipe flow and total drop

Let `n` pipes be oriented along the
path `i.castSucc → i.succ` on `Fin (n + 1)`. Suppose the pipe-flow equations
hold with net inflow `-Q` at `0`, `Q` at `Fin.last n`, and zero elsewhere
(the two terms cancel when `n = 0`). Then every signed branch flow is `Q`,
and the potential at `0` minus that at `Fin.last n` is `(∑ i, R i) * Q * |Q|`.
This is zero for the empty path. No sign condition on resistances is needed.
