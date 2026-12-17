# Max Window PValue neg

Negating the observed matrix and all `T` draws gives the deletion left-tail p-value
`(1 + c) / (T + 1)`. Here `c` counts draws whose minimum length-`L` window mean is less than or
equal to the observed window mean at `k`. Each such draw counts once, including ties.
