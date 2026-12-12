# Key-guessing security of anonymous key exchange

An _anonymous key exchange_ protocol is a pair of interacting probabilistic algorithms producing a transcript and a shared key. Here, at each security parameter n ∈ ℕ, the pair is represented by its joint honest execution law on transcript/key pairs of types T n × K n, with decidable key equality. An adversary family consists of probabilistic maps A n from transcripts of type T n to keys of type K n; computational efficiency is represented by a supplied admissibility predicate on whole families.

It is _secure against eavesdroppers_ in the key-guessing sense if and only if every efficient adversary given the transcript of an honest execution outputs the shared key with negligible probability. The adversary's random output is sampled after the honest execution using only its transcript. Negligibility means that, for each admissible family, its success probability is bounded for every n by a rational-valued function e such that, for every c ∈ ℕ, eventually e(n) ≤ 1/nᶜ.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", version 0.5, 2020, Section 10.1 (p. 399), Attack Game 10.1 and Definition 10.1, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_5.pdf>.
