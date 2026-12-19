# Equivalence of the random oracle and ideal cipher models

Holenstein, Künzler and Tessaro proved that the 14-round Feistel network with random-oracle round functions is indifferentiable from a random permutation, so the random oracle and ideal cipher models are equivalent.

**Theorem (Holenstein–Künzler–Tessaro, 2011).** Let $\Psi^{14}$ be the $14$-round Feistel network on $\{0,1\}^{2n}$ whose round functions are independent random oracles $F_1, \dots, F_{14} : \{0,1\}^n \to \{0,1\}^n$. There is a simulator $S$, making polynomially many queries to a uniformly random permutation $P$ of $\{0,1\}^{2n}$ (in both directions), such that every distinguisher making $q$ queries distinguishes $(\Psi^{14}, F_1, \dots, F_{14})$ from $(P, S^P)$ with advantage at most $\mathrm{poly}(q)/2^n$. Consequently a random oracle can be used to build an ideal cipher (keyed by including the key in each round function's input), and the random oracle model and the ideal cipher model are equivalent with respect to single-stage security.

## Expansion

The simulator answers round-function queries lazily and, whenever a query completes a partial chain in designated detection rounds, completes the chain by querying $P$ and then adapts two middle round functions so the chain is consistent with $P$. The proof bounds the probability that adapting fails (because the values to be set are already defined) and that the simulator's recursion blows up, and uses a sequence of hybrid systems to show the distinguisher's views are close.

Key unstated prerequisites needed before this node is ready for formalization:

- Indifferentiability and its composition theorem.
- The ideal cipher model and random permutations.
- Feistel networks and chain-completion simulators.

## Depends on

- [Ideal cipher model](../../security-games/probabilistic-oracle-programs/ideal-cipher-model.md)
- [The random oracle model](../../public-key/random-oracle-constructions/the-random-oracle-model.md)

## Proof depends on

- [Ideal cipher model](../../security-games/probabilistic-oracle-programs/ideal-cipher-model.md)
- [The random oracle model](../../public-key/random-oracle-constructions/the-random-oracle-model.md)
- [Luby–Rackoff theorem](../../symmetric-key/pseudorandom-constructions/lubyrackoff-theorem.md)

## Sources

- T. Holenstein, R. Künzler and S. Tessaro, "The equivalence of the random oracle model and the ideal cipher model, revisited", Proc. 43rd ACM STOC (2011), 89–98, [https://doi.org/10.1145/1993636.1993650](https://doi.org/10.1145/1993636.1993650) (main theorem on 14-round Feistel indifferentiability).
