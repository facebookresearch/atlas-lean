# Theorem 7.10

**Theorem 7.10** (Boneh and Shoup, Section 7.5). For a nonce-respecting forger `A` with
uniform coins on a finite nonempty type, the probability of a strong forgery against the
nonce-based Carter–Wegman MAC built from `F` (Attack Game 7.4) is at most
`PRFadv[B_F, F] + DUFadv[B_H, H] + 1 / |T|`, with `B_F = noncePrfReduction H A.forge` and
`B_H = nonceDufReduction A d` for any default triple `d`. Unlike bound (7.24) of Theorem 7.9, the
bound has no randomizer-collision term and needs no query budget.
