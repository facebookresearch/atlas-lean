# Relabel Insert

The index built from `u`, defined per destination bit: for each `p < N`, pick
a preimage `q < n` of `p` under `π` when one exists and take bit `q` of `s`,
otherwise keep bit `p` of `u`. When `π` is injective on `q < n` and `π q < N`
for those `q`, this is exact replacement (`qBit_relabelInsert_self`); a
destination at or beyond `N` cannot be stored.
