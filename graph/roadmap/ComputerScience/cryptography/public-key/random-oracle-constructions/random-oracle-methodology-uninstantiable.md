# The random oracle methodology is unsound

Canetti, Goldreich and Halevi constructed signature and encryption schemes that are secure in the random oracle model but insecure under every efficient instantiation of the oracle, showing the methodology is unsound in general.

**Theorem (Canetti–Goldreich–Halevi, 2004).** There exist (a) a signature scheme and (b) a public-key encryption scheme such that each is secure in the random oracle model (existentially unforgeable under adaptive chosen-message attack, respectively semantically secure), but for every efficiently computable function ensemble $\mathcal{H}$ used to implement the random oracle, the resulting scheme is insecure: there is a probabilistic polynomial-time adversary that, given the description of a randomly chosen function from $\mathcal{H}$, forges signatures (respectively breaks semantic security) with non-negligible probability. The constructions are based on correlation intractability: no function ensemble is correlation intractable for all efficiently checkable relations.

## Expansion

Modify a secure scheme so that it behaves insecurely (for example, outputs its secret key) on inputs $x$ for which the oracle's answer satisfies a relation $R(x, \mathcal{O}(x))$ that a random oracle satisfies only with negligible probability. For any efficient ensemble, the adversary picks $x$ to be (a description of) the function itself, and the relation "the program $x$ evaluated on $x$ gives $\mathcal{O}(x)$" is satisfied; universal argument systems make this relation efficiently checkable for programs of unbounded polynomial size.

Key unstated prerequisites needed before this node is ready for formalization:

- The random oracle model and its instantiation by function ensembles.
- Correlation intractability of function ensembles.
- Universal arguments (or CS proofs) for verifying program evaluation.

## Depends on

- [The random oracle model](the-random-oracle-model.md)

## Proof depends on

- [The random oracle model](the-random-oracle-model.md)
- [Full-domain-hash signatures](full-domain-hash-signatures.md)

## Sources

- R. Canetti, O. Goldreich and S. Halevi, "The random oracle methodology, revisited", J. ACM 51(4) (2004), 557–594, [https://doi.org/10.1145/1008731.1008734](https://doi.org/10.1145/1008731.1008734) (main theorems on uninstantiable schemes).
