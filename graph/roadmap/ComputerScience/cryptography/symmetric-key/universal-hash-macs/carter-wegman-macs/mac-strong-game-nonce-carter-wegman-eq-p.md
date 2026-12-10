# Game 0 is the real world of `B_F`

**Game 0 is the real world of `B_F`** (Boneh and Shoup, proof of Theorem 7.10). For a forger
`A` with uniform coins on a finite nonempty type `S`, the strong forgery experiment against the
nonce-based Carter–Wegman MAC built from `F` (Attack Game 7.4) has the same distribution as the
real world of the PRF experiment for `F` with the PRF adversary `noncePrfReduction H A.forge`.
The forger need not respect nonces here.
