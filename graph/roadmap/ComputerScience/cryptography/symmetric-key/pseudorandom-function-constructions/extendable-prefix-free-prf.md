# Extendable prefix-free pseudorandom function

The wanted predicate classifies exactly
those families `F n : K n → X n^{≤ ℓ n} → Y n` that are prefix-free PRFs and, separately,
extendable for every security parameter and key. Prefix-free security quantifies over the
supplied efficient distinguisher class and prohibits proper prefixes, while allowing repeated
queries. Extendability preserves equality of outputs after a common valid one-block extension.

Finite block, key, output and coin types, with nonempty keys, outputs and coins, make the
uniform experiments well-defined. The bounded input domain includes the empty sequence.
The efficiency class is explicit because the oracle framework does not model polynomial
running time; the predicate records security relative to that class, without imposing an
algorithm for evaluating `F`.

## Sources

- M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom Functions Revisited: The Cascade Construction and its Concrete Security*, FOCS 1996, Sections 3–4; M. Bellare, J. Kilian and P. Rogaway, *The Security of the Cipher Block Chaining Message Authentication Code*, JCSS 61(3), 2000; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Definition 6.4 (extendability).
