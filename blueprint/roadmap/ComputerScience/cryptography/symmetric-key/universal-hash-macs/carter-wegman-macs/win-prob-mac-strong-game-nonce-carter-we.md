# The random-function game

**The random-function game** (Boneh and Shoup, proof of Theorem 7.10). Against the
nonce-based Carter–Wegman MAC built from a truly random function `f : N → T`, which serves as its
own key, a nonce-respecting forger with any coins forges with probability at most
`DUFadv[B_H, H] + 1 / |T|`, for every default triple `d` of `B_H`.
