# Hardness assumptions

## A counting lemma

- [Comparing tests on uniform samples](win-prob-map-uniform-le-of-equiv.md)

## Discrete logarithm and computational Diffie–Hellman

- [Discrete-logarithm experiment](dlog-game.md)
- [Discrete-logarithm advantage](dlog-advantage.md)
- [Computational Diffie–Hellman experiment](cdh-game.md)
- [CDH advantage](cdh-advantage.md)
- [CDH solver from a discrete-logarithm solver](cdh-of-dlog.md)
- [CDH hardness implies discrete-logarithm hardness](dlog-advantage-le-cdh-advantage.md)
- [DDH distinguisher from a CDH solver](ddh-of-cdh.md)
- [On real triples the distinguisher runs the CDH experiment](ddh-real-ddh-of-cdh.md)
- [The CDH-based distinguisher on random triples](win-prob-ddh-rand-ddh-of-cdh.md)
- [DDH advantage of the distinguisher built from a CDH solver](ddh-advantage-ddh-of-cdh.md)
- [DDH hardness implies CDH hardness](cdh-advantage-le-ddh-advantage.md)
- [DDH hardness implies discrete-logarithm hardness](dlog-advantage-le-ddh-advantage.md)

## RSA and factoring

- [RSA-inversion experiment](rsa-game.md)
- [RSA-inversion advantage](rsa-advantage.md)
- [Nontrivial factorization](is-factorization.md)
- [Factoring experiment](factor-game.md)
- [Factoring advantage](factor-advantage.md)
- [Factorizations of a product of two primes](eq-or-eq-of-mul-eq.md)
- [Modular inverse of an exponent](mul-inv-val-mod-eq.md)
- [RSA inverter from a factoring algorithm](rsa-of-factor.md)
- [The inverse exponent inverts RSA encryption](pow-inv-val-pow.md)
- [Correctness of the reduction from RSA to factoring](rsa-of-factor-pow-e.md)
- [RSA hardness implies factoring hardness](factor-advantage-le-rsa-advantage.md)

- [RSA inversion versus factoring](rsa-inversion-versus-factoring.md)

## Learning with errors

- [LWE error distribution](lwe-errors.md)
- [Search LWE experiment](lwe-search-game.md)
- [Search LWE advantage](lwe-search-advantage.md)
- [Real LWE experiment](lwe-real.md)
- [Random LWE experiment](lwe-rand.md)
- [Decision LWE advantage](lwe-advantage.md)
- [Decision learning-with-errors assumption](learning-with-errors.md)
- [Regev's LWE public-key cryptosystem](regev-lwe-cryptosystem.md)
- [Decryption error of Regev's cryptosystem](regev-decryption-error.md)
- [The periodic normal distribution and its discretization](periodic-normal-distribution-and-its-discretization.md)
- [Sums of independent periodic normal samples](sums-of-periodic-normal-samples.md)
- [Discretizing samples one at a time moves their sum by at most their number](discretizing-samples-one-at-a-time.md)
- [The number of samples of Regev's cryptosystem is below p/32](regev-samples-below-p-over-32.md)
- [Regev's parameters make decryption errors negligible](regev-parameters-negligible-decryption-error.md)
- [Telling encryptions of 0 from uniform pairs suffices](telling-encryptions-of-zero-from-uniform-pairs-suffices.md)
- [A bounded function with a large mean is often large](a-bounded-function-with-a-large-mean-is-often-large.md)
- [Random subset sums of uniform group elements are nearly uniform](random-subset-sums-are-nearly-uniform.md)
- [Encryptions of 0 under a uniform public key are nearly uniform](encryptions-of-zero-under-a-uniform-key-are-nearly-uniform.md)
- [Semantic security of Regev's cryptosystem from learning with errors](regev-semantic-security.md)

## Key-indexed trapdoor functions

The variable-time definitions use [exact fair-bit sampling with a running-time tail](../../security-games/fair-bit-sampling-with-a-running-time-tail/README.md).

- [Index](index-2.md)
- [Data of a key-indexed trapdoor family](family.md)
- [Generated](generated.md)
- [Trapdoor correctness at matching keys](correct-at.md)
- [Finite-domain inverse laws](bij-on-and-right-inv-on.md)
- [Deterministic operations of a trapdoor family](deterministic-core.md)
- [Variable-time trapdoor function scheme](variable-time-trapdoor-function-scheme.md)
- [Trapdoor permutations](trapdoor-permutations.md)
- [One-way experiment on a public transcript](transcript-game.md)
- [One-wayness against variable-time public-transcript algorithms](is-transcript-one-way.md)
- [One-wayness against efficient interactive adversaries](interactive-one-wayness.md)

## Bounded-coin schemes

- [Bounded-coin trapdoor function scheme](is-bounded-coin-function-scheme.md)
- [Nonempty bounded-coin domains](bounded-coin-domain-nonempty.md)
- [A restriction of exact bounded-coin sampling](bounded-coin-domain-cardinality.md)
- [Bounded-coin trapdoor permutation scheme](is-bounded-coin-permutation-scheme.md)
- [The bounded-coin one-way experiment](bounded-coin-one-way-game.md)
- [Bounded-coin one-wayness](is-bounded-coin-one-way.md)

## Further hardness assumptions and constructions

- [Black-box constructions and oracle separations](black-box-constructions-and-oracle-separations.md)
- [No relativizing construction of key agreement from one-way permutations](no-relativizing-construction-of-key-agreement.md)
- [Bits](bits.md)
- [Query](query.md)
- [Program](program.md)
- [Decode](decode.md)
- [Black Box](black-box.md)
- [Run](run.md)
- [Success](success.md)
- [Shoup Generic Dlog Lower Bound](shoup-generic-dlog-lower-bound.md)
