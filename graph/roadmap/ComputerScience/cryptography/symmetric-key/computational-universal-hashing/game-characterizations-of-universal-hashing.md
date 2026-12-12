# Collision-game characterization of universal hashing

Let $H_k : M \to T$ be a keyed family whose keys $k$ range over a finite nonempty set $K$, and let $\varepsilon \ge 0$. Then $H$ is [$\varepsilon$-universal](../../hash-functions/bounded-universal-hash-functions.md), that is, every pair of distinct messages collides with probability at most $\varepsilon$ under a uniform key, if and only if every adversary that, given no information about the key, outputs an ordered pair of distinct messages wins the [collision game](../semantics-of-key-blind-hash-games/collision-game.md) with probability at most $\varepsilon$. Here an adversary is any probability distribution on ordered pairs of distinct messages, drawn independently of the uniform key, with no efficiency or finiteness assumption; it wins when the two messages have the same hash.

## Proof sketch

An adversary's output is independent of the key, so its winning probability is an average of pairwise collision probabilities, which is at most their maximum; conversely, the adversary that outputs a fixed pair wins with that pair's collision probability.

## Remarks

The source's claims beyond the statement above. For an abelian group $T$, the analogous characterization of $\varepsilon$-difference-universality by the difference game: see [Difference-game characterization of bounded difference universality](difference-universal-iff-difference-game.md). When the messages can be enumerated, a maximizing pair can be found by exhaustive search independently of the key: see [An optimal deterministic collision adversary](exists-maximizing-collision-pair.md) and [An optimal deterministic difference adversary](exists-maximizing-difference-target.md).

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>: Attack Game 7.1, Definition 7.2 and equation (7.1), pp. 253–254.
- J. L. Carter and M. N. Wegman, "Universal classes of hash functions", *Journal of Computer and System Sciences* 18(2) (1979), 143–154: p. 144, "Properties of Universal Classes" (the collision bound for a class of functions).
