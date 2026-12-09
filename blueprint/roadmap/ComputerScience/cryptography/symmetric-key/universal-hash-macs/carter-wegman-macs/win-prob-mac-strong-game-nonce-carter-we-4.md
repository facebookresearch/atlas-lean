# The nonce-based Carter–Wegman MAC with an `ε`-DUF

**The nonce-based Carter–Wegman MAC with an `ε`-DUF** (Boneh and Shoup, Theorem 7.10 with the
difference advantage bounded by `ε`). If `H` is an `ε`-DUF in the per-pair form of
Definition 7.5, then a nonce-respecting forger with uniform coins on a finite nonempty type forges
against the MAC built from any keyed function `F` with probability at most
`PRFadv[B_F, F] + ε + 1 / |T|`, with `B_F = noncePrfReduction H A.forge`.
