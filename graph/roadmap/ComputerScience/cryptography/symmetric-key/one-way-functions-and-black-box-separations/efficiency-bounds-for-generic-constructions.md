# Efficiency lower bounds for black-box constructions from one-way permutations

Gennaro, Gertner, Katz and Trevisan proved that black-box constructions of pseudorandom generators, hash functions, encryption and signatures from one-way permutations must call the permutation many times, matching known constructions.

**Theorem (Gennaro–Gertner–Katz–Trevisan, 2005).** Let $\pi$ be a one-way permutation on $n$-bit strings that is secure against circuits of size $s = s(n)$, accessed only as an oracle. Every fully black-box construction from $\pi$ of a pseudorandom generator that stretches its seed by $\ell$ bits, with security proven by a black-box reduction, must make $\Omega(\ell / \log s)$ queries to $\pi$ on some input. Analogous lower bounds hold for universal one-way hash functions compressing by $\ell$ bits, for private-key encryption of messages $\ell$ bits longer than the key, and for one-time signatures on $\ell$-bit messages, each requiring $\Omega(\ell / \log s)$ oracle calls. These bounds are tight up to constant factors for pseudorandom generators by the Blum–Micali–Yao and Goldreich–Levin construction.

## Expansion

Model the permutation as a random permutation in which a hidden set of $2^{n-\log s}$-sized structure is planted so that inversion is possible exactly with $s$ work; a construction that makes $q$ queries can extract at most about $q \log s$ bits of pseudo-entropy from it, because each query to a random permutation that the distinguisher can partly invert reveals only $O(\log s)$ bits of entropy. An incompressibility (or counting) argument then shows that $q = o(\ell/\log s)$ queries cannot stretch by $\ell$ bits while the permutation remains $s$-secure.

Key unstated prerequisites needed before this node is ready for formalization:

- Fully black-box constructions with black-box security reductions.
- Random permutations as one-way permutations of concrete security $s$.
- Pseudorandom generators, universal one-way hash functions and one-time signatures.

## Depends on

- [Black-box constructions and oracle separations](../../public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)

## Proof depends on

- [Black-box constructions and oracle separations](../../public-key/hardness-assumptions/black-box-constructions-and-oracle-separations.md)
- [Pseudorandom generators exist if and only if one-way functions exist](../pseudorandom-generators/pseudorandom-generators-exist-if-and-only-if.md)

## Sources

- R. Gennaro, Y. Gertner, J. Katz and L. Trevisan, "Bounds on the Efficiency of Generic Cryptographic Constructions", SIAM J. Comput. 35(1) (2005), 217–246, [https://doi.org/10.1137/s0097539704443276](https://doi.org/10.1137/s0097539704443276) (main lower-bound theorems for pseudorandom generators and related primitives).
