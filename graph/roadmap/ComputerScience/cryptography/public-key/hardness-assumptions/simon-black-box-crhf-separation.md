# Simon's theorem: no black-box construction of collision-resistant hash functions from one-way permutations

Collision-resistant hash functions are strictly stronger than one-way permutations with respect to black-box reductions: no fully black-box construction can build a collision-resistant hash family from an arbitrary one-way permutation.

**Theorem (Simon, 1998).** There exists an oracle distribution $(f, \mathcal{C})$—consisting of a family $f = (f_n)_{n \in \mathbb{N}}$ of independent uniformly random permutations $f_n : \{0, 1\}^n \to \{0, 1\}^n$, together with a randomized collision-finding oracle $\mathcal{C}$ that, given any oracle circuit $C^f$ computing a compressing function, samples an input $x$ uniformly at random and then outputs $(x, x')$ with $x'$ sampled uniformly at random from the fiber $(C^f)^{-1}(C^f(x))$—such that with probability $1$ over $(f, \mathcal{C})$:

1. $f$ remains a one-way permutation family against every polynomial-query oracle adversary given access to both $f$ and $\mathcal{C}$;
2. every compressing oracle circuit $H^f$ admits a single-query collision finder using $\mathcal{C}$ (succeeding with overwhelming probability whenever $H^f$ shrinks its input by at least $\omega(\log n)$ bits, or constantly many bits with constant probability).

Consequently, there is no fully black-box reduction from the collision resistance of a compressing hash family to the one-wayness of a permutation family.

## Depends on

- [Collision resistance](../../security-games/collision-resistant-and-target-collision-resista/collision-resistant.md)
- [One-way permutation families](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-permutation.md)
- [Black-box constructions and oracle separations](black-box-constructions-and-oracle-separations.md)

## Proof depends on

None.

## Expansion

Formalize fully black-box cryptographic reductions ([black-box constructions and oracle separations](black-box-constructions-and-oracle-separations.md)) and Simon's fiber-weighted collision-finding oracle $\mathcal{C}$ (sampling $x$ uniformly, evaluating $y = C^f(x)$, and returning $(x, x')$ with $x' \leftarrow (C^f)^{-1}(y)$ uniformly). Prove the core query-complexity lemma: any adversary making $q = \mathrm{poly}(n)$ queries to $(f, \mathcal{C})$ succeeds in inverting $f_n(z)$ on a random $z \in \{0, 1\}^n$ with probability at most $\mathrm{poly}(q) / 2^n$ (showing via a lazy-sampling simulation argument that answers from $\mathcal{C}$ on circuits independent of $z$ reveal at most negligible information about $f_n^{-1}(z)$, because a random preimage in $(C^f)^{-1}(C^f(x))$ almost never hits $f_n^{-1}(z)$ unless the circuit already queried $f_n^{-1}(z)$).

## Sources

- D. R. Simon, "Finding collisions on a one-way street: can secure hash functions be based on general assumptions?", *Advances in Cryptology — EUROCRYPT 1998*, LNCS 1403, Springer, 1998, 334–351.
