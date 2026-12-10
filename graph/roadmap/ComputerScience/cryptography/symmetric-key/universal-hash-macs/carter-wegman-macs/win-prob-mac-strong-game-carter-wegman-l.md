# Security of the Carter–Wegman MAC

**Security of the Carter–Wegman MAC** (Boneh and Shoup, Theorem 7.9, bound (7.24)). Let `H` be
a keyed hash with a finite nonempty key type into a finite abelian group `T`, let `F` be a keyed
function with a finite nonempty key type from a finite nonempty randomizer type `R` to `T`, and let
`A` be a forger with uniform coins on a finite nonempty type that makes at most `Q` tagging
queries. Then `A` outputs a strong forgery against the Carter–Wegman MAC built from `H` and `F`
(Attack Game 6.1) with probability at most `PRFadv[B_F, F] + DUFadv[B_H, H] + Q² / (2 |R|) +
1 / |T|`, for the PRF adversary `B_F = prfReduction H Q A.forge` and the difference adversary
`B_H = dufReduction A d`, with any default triple `d`.
