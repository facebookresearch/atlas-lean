# The PRF step

**The PRF step** (Boneh and Shoup, proof of Theorem 7.10). For a forger `A` with uniform
coins on a finite nonempty type, the advantage between the strong forgery experiments against
the nonce-based Carter–Wegman MAC built from `F` and against the one built from a truly random
function `f : N → T`, which serves as its own key, equals the PRF advantage of
`noncePrfReduction H A.forge` against `F`.
