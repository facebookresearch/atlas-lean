# Lemma 11.7

`Tbrauns` is linear: `Tbrauns k xs ≤ 9 * (|xs| + 1)`.
Proof by induction on `|xs|`, using (11.17), (11.18), and `Ttake`/`Tdrop`.
Unfolding gives `3A + B + Tbrauns (k+1) zs + 5` with `A = min 2^k |xs|`
and `B = min 2^k |zs| ≤ A`; the cases `2^k ≤ |xs|` / `|xs| ≤ 2^k` then
close by arithmetic (`|zs| = |xs| - 2^k`, `|zs| = 0` respectively).
