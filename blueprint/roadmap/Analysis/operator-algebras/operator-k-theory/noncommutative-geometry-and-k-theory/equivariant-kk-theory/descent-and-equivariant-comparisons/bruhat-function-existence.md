# Existence of Bruhat functions

For second-countable locally compact G and closed H, a Bruhat function exists.

## Proof sketch

First construct a continuous normalized Bruhat section α₀ using a locally finite
partition of unity on G/H and compactly supported bumps. Choose κ≥0 in C_c(G) with ∫κ=1
and put α=κ*α₀ using left convolution. Normalization and proper fibre support survive
this convolution. Haar invariance gives sup_s ∫_H|α(g^{-1}sh)−α(sh)|dh≤||L_gκ−κ||₁→0,
supplying the required global uniform continuity.

## Depends on

- [Bruhat functions for closed subgroups](bruhat-function.md)

## Sources

- Siegfried Echterhoff, Crossed Products and the Mackey–Rieffel–Green Machine, same published book, 2017 — [checked edition](https://arxiv.org/abs/1006.4975v4), §7.1, p.37, published existence input from Bourbaki Integration; local partition construction spelled out here.
- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998 — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem 20.5.4, pp.209–210.
- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998; Siegfried Echterhoff, published crossed-product chapter, 2017 — [checked edition](https://arxiv.org/abs/1006.4975v4), BK20.5.4 and MG §7.1 provide the standard Bruhat section; the left-convolution strengthening and uniform bound are the explicit derivation here.
