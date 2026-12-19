# Goldwasser–Micali–Rivest signatures secure against adaptive chosen-message attack

Goldwasser, Micali and Rivest constructed the first signature scheme provably existentially unforgeable under adaptive chosen-message attack, assuming claw-free permutation pairs such as those from factoring.

**Theorem (Goldwasser–Micali–Rivest, 1988).** Assume there is a family of claw-free trapdoor permutation pairs, that is, pairs of permutations $(f_0, f_1)$ on a common domain, sampled with trapdoors allowing inversion of both, such that no probabilistic polynomial-time algorithm can find $x, y$ with $f_0(x) = f_1(y)$ with non-negligible probability. (Such families exist if factoring Blum integers is hard.) Then there is a digital signature scheme that is existentially unforgeable under adaptive chosen-message attack: no probabilistic polynomial-time adversary with signing-oracle access outputs a valid signature on a message not previously queried, except with negligible probability.

## Expansion

The scheme authenticates messages along a tree: each node holds a fresh key of a one-time scheme built from claw-free pairs (signing a string by applying the inverses $f_{b}^{-1}$ in the order of its prefix-free encoded bits), and each node signs its children's keys, with the leaves signing messages. A forgery either produces a new path through the tree or reuses a node's key on a different value, and in either case the two different preimage sequences of the same value yield a claw.

Key unstated prerequisites needed before this node is ready for formalization:

- Claw-free permutation pairs and their construction from factoring.
- Prefix-free encodings and one-time signatures from claw-free pairs.
- Existential unforgeability under adaptive chosen-message attack.

## Depends on

- [Trapdoor permutations](../../hardness-assumptions/trapdoor-permutations.md)

## Proof depends on

- [Rompel: one-way functions are necessary and sufficient for secure signatures](../../../signatures-and-protocols/lamport-signature/one-time-signature-encodings/rompel-signatures-from-one-way-functions.md)
- [Trapdoor permutations](../../hardness-assumptions/trapdoor-permutations.md)

## Sources

- S. Goldwasser, S. Micali and R. L. Rivest, "A Digital Signature Scheme Secure Against Adaptive Chosen-Message Attacks", SIAM J. Comput. 17(2) (1988), 281–308, [https://doi.org/10.1137/0217017](https://doi.org/10.1137/0217017) (main theorem on security of the GMR scheme).
