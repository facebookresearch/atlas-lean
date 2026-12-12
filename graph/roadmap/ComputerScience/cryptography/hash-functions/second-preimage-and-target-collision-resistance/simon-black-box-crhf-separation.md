# Simon's theorem: no black-box construction of collision-resistant hash functions from one-way permutations

Collision-resistant hash functions are strictly stronger than one-way permutations with respect to black-box reductions: no fully black-box construction can build a collision-resistant hash family from an arbitrary one-way permutation.

**Theorem (Simon, 1998).** There exists an oracle distribution $(f, \mathcal{C})$—consisting of a uniformly random permutation $f$ on $\{0, 1\}^n$ together with a randomized collision-finding oracle $\mathcal{C}$ that, given any oracle circuit $C^f$ computing a compressing function, outputs a uniformly random colliding input pair $(x, x')$ with $C^f(x) = C^f(x')$—such that with probability $1$ over $(f, \mathcal{C})$:

1. $f$ remains one-way against every polynomial-query oracle adversary given access to both $f$ and $\mathcal{C}$;
2. every compressing oracle circuit $H^f$ admits a single-query collision finder using $\mathcal{C}$.

Consequently, there is no fully black-box reduction from the collision resistance of a compressing hash family to the one-wayness of a permutation (or one-way function).

## Depends on

- [Collision resistance implies second-preimage resistance](of-collision-resistant.md)

## Proof depends on

- [Collision resistance implies second-preimage resistance](of-collision-resistant.md)

## Expansion

Formalize fully black-box cryptographic reductions (Reingold–Trevisan–Vadhan) and Simon's collision-finding oracle $\mathcal{C}$ (which samples $x$ uniformly, evaluates $y = C^f(x)$, and samples $x'$ uniformly from $(C^f)^{-1}(y)$). Prove the core query-complexity lemma: any adversary making $q = \mathrm{poly}(n)$ queries to $(f, \mathcal{C})$ succeeds in inverting $f(z)$ on a random $z \in \{0, 1\}^n$ with probability at most $\mathrm{poly}(q) / 2^n$ (by showing via a lazy-sampling / simulation argument that answers from $\mathcal{C}$ on circuits independent of $z$ reveal at most negligible information about $f^{-1}(z)$, because a random preimage of $C^f(x)$ almost never hits $f^{-1}(z)$ unless the circuit already queried $f^{-1}(z)$).

## Sources

- D. R. Simon, "Finding collisions on a one-way street: can secure hash functions be based on general assumptions?", *Advances in Cryptology — EUROCRYPT 1998*, LNCS 1403, Springer, 1998, 334–351.
