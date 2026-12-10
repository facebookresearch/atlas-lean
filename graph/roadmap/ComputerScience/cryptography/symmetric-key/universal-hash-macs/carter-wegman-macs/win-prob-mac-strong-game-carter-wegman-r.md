# Games 1 and 2 of the proof of Theorem 7.9, with `B_H`

**Games 1 and 2 of the proof of Theorem 7.9, with `B_H`** (Boneh and Shoup, Section 7.4,
equations (7.27)–(7.31)). Let `H` be a keyed hash with a finite nonempty key type into a finite
abelian group `T`, and let `R` be a finite nonempty randomizer type. Against the Carter–Wegman MAC
built from a truly random function `f : R → T`, which is uniform and serves as its own key, every
forger `A` that makes at most `Q` tagging queries, with any coins, outputs a strong forgery
(Attack Game 6.1) with probability at most `DUFadv[B_H, H] + Q² / (2 |R|) + 1 / |T|`. Here
`DUFadv[B_H, H]` is the probability that `B_H = dufReduction A d` wins the difference experiment
against `H`, for any default triple `d`.
