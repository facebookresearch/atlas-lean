# Blocking loop

**Blocking loop** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25, Methods). A `k`-blocking
loop is a set of `k` flip edges `{u i, v i}`, `i : Fin k`, pairwise distinct, such that `u (i + 1)`
is a proper ancestor of `v i` in the forest for every `i`, the index `i + 1` taken modulo `k`
(`finRotate k i`).
