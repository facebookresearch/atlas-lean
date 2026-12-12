# Bal L

`balL`: readjust after an insertion into the left child (book Fig. 9.1).
The `Leaf` branches are dead code: `ht AB = ht C + 2` is impossible for
`AB = Leaf` (it would need `0 = ht C + 2`), and in the `else` branch
`ht B > ht A ≥ 0` is impossible for `B = Leaf`.
