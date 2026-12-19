# Round lower bound for statistically hiding commitments

Haitner, Hoch, Reingold and Segev proved that every fully black-box construction of statistically hiding commitments from one-way permutations needs a nearly linear number of rounds, matching known constructions.

**Theorem (Haitner–Hoch–Reingold–Segev, 2015).** Consider fully black-box constructions of a statistically hiding bit-commitment scheme from a one-way permutation $\pi : \{0,1\}^n \to \{0,1\}^n$: the sender and receiver are oracle algorithms that use $\pi$ only as an oracle, statistical hiding holds for every permutation oracle, and there is a probabilistic polynomial-time oracle reduction that, given oracle access to $\pi$ and to any (possibly inefficient) sender that breaks binding with non-negligible probability, inverts $\pi$ with non-negligible probability. Every such construction has $\Omega(n/\log n)$ rounds of interaction, and in every such construction the sender communicates $\Omega(n)$ bits. The same bounds hold for constructions from families of trapdoor permutations on $n$ bits. Both bounds are tight up to constant factors, by the interactive-hashing construction of Naor, Ostrovsky, Venkatesan and Yung.

## Expansion

The proof constructs a collision-finding oracle for interactive protocols that extends Simon's oracle: given a partial transcript of the commitment protocol, it samples a uniformly random sender's random tape consistent with it, which lets a cheating sender equivocate whenever the protocol fails to be binding. A statistically hiding protocol with few rounds lets this oracle break binding with substantial probability. On the other hand, by a reconstruction argument in the style of Gennaro and Trevisan, a random permutation remains hard to invert even relative to this oracle unless the oracle's answers reveal many bits about $\pi$; each round can reveal only $O(\log n)$ useful bits to a polynomial-time reduction, which yields the round bound, and a similar counting over the sender's messages gives the communication bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Fully black-box constructions and reductions, and statistically hiding commitments.
- Simon's collision-finding oracle and its extension to interactive protocols.
- The Gennaro–Trevisan reconstruction paradigm for random permutations.

## Depends on

- [Naor's bit commitment from a pseudorandom generator](naor-bit-commitment.md)
- [Black-box constructions and oracle separations](../../../public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)

## Proof depends on

- [Black-box constructions and oracle separations](../../../public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)

## Sources

- I. Haitner, J. J. Hoch, O. Reingold and G. Segev, "Finding collisions in interactive protocols — tight lower bounds on the round and communication complexities of statistically hiding commitments", SIAM J. Comput. 44(1) (2015), 193–242, [https://doi.org/10.1137/130938438](https://doi.org/10.1137/130938438) (the main theorem on round and communication lower bounds for statistically hiding commitments from one-way and trapdoor permutations).
