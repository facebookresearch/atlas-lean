# Cyclic and prime-order group families

A cyclic group family is a uniform polynomial-time setup, together with polynomial-time algorithms for the group operation, inversion, equality and the element encoding, of finite cyclic groups with distinguished generators. A prime-order family also has prime group orders, and a decodable family can also recognize encodings.

**Data.** Fix:

- a type $D$ of group descriptions, with a [bitstring encoding](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md);
- for each $d \in D$, a finite commutative group $G_d$, an order $q_d \ge 1$ and a generator $g_d \in G_d$;
- a bitstring encoding of the pairs $(d, x)$ with $x \in G_d$, the *input encoding*, fixed before the algorithms below.

[*Candidate algorithms*](group-family-algorithms.md) consist of:

- an element encoding $\mathrm{enc}_d : G_d \to \{0,1\}^*$;
- a sampler that maps the security parameter in unary, $1^n$, and a string of random bits to a description, with a polynomial $\rho$ giving the number $\rho(n)$ of random bits;
- maps $d \mapsto \mathrm{gen}(d)$, a bit string, and $d \mapsto \mathrm{ord}(d)$, a natural number;
- multiplication $\mathrm{mul}(d, s, t)$, inversion $\mathrm{inv}(d, s)$ and an equality test $\mathrm{eq}(d, s, t)$ on bit strings.

The [*setup*](setup.md) at $n$ runs the sampler on $1^n$ and $\rho(n)$ uniformly random bits. A description $d$ is *possible at $n$* when setup at $n$ outputs it with positive probability.

**Definition.** The candidate algorithms form a *cyclic group family* when the following hold.

1. The sampler, $\mathrm{gen}$, $\mathrm{ord}$, $\mathrm{mul}$, $\mathrm{inv}$ and $\mathrm{eq}$ are [polynomial-time computable](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md) under the canonical encodings. The order uses the canonical binary encoding of natural numbers.
2. The map $(d, x) \mapsto \mathrm{enc}_d(x)$ is [polynomial-time computable](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md) with respect to the input encoding and the canonical encoding of bit strings.
3. There is a polynomial $\sigma$ such that, for every $n$, every description $d$ possible at $n$ and every $x \in G_d$, the length of the input encoding of $(d, x)$ plus the length of $\mathrm{enc}_d(x)$ is at most $\sigma(n)$.
4. For every $n$ and every description $d$ possible at $n$:
   - $\mathrm{gen}(d) = \mathrm{enc}_d(g_d)$ and $\mathrm{ord}(d) = q_d$;
   - $G_d$ has exactly $q_d$ elements, each of them a power of $g_d$;
   - $\mathrm{enc}_d$ is injective;
   - $\mathrm{mul}(d, \mathrm{enc}_d(x), \mathrm{enc}_d(y)) = \mathrm{enc}_d(xy)$ and $\mathrm{inv}(d, \mathrm{enc}_d(x)) = \mathrm{enc}_d(x^{-1})$ for all $x, y \in G_d$;
   - $\mathrm{eq}(d, \mathrm{enc}_d(x), \mathrm{enc}_d(y))$ is true exactly when $x = y$.

A cyclic group family is *prime-order* when, in addition, it [has prime order](has-prime-order.md): $q_d$ is prime for every $n$ and every description $d$ possible at $n$.

A cyclic group family is *decodable* when, in addition, it [has a decodable encoding](has-decodable-encoding.md): there is a polynomial-time computable recognizer $r$ such that, for every $n$, every description $d$ possible at $n$ and every bit string $s$, $r(d, s)$ is true exactly when $s = \mathrm{enc}_d(x)$ for some $x \in G_d$.

## Related topics

- Experiments relative to the setup law: the [discrete-logarithm](dlog-game.md), [CDH](cdh-game.md), [real DDH](ddh-real.md) and [random DDH](ddh-rand.md) experiments averaged over the setup.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.
