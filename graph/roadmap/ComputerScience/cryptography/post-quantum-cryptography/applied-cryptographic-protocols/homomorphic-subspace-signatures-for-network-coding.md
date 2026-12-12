# Linearly homomorphic subspace signatures for network coding

A linearly homomorphic subspace signature authenticates a vector space $V \subseteq \mathbb{F}_p^n$ so that intermediate network-coding nodes can combine signed packets $(v_i, \sigma_i)$ into a valid signature on any linear combination $\sum_i \alpha_i v_i \in V$, while preventing forgeries outside $V$.

In linear network coding, a source splits a file identified by a tag $\mathrm{id}$ into basis vectors $v_1, \dots, v_m \in \mathbb{F}_p^n$ spanning a subspace $V = \operatorname{span}(v_1, \dots, v_m) \subseteq \mathbb{F}_p^n$, and intermediate routers forward random $\mathbb{F}_p$-linear combinations of received vectors.

A **linearly homomorphic subspace signature scheme** consists of four algorithms $(\mathsf{Setup}, \mathsf{Sign}, \mathsf{Combine}, \mathsf{Verify})$:

1. $\mathsf{Setup}(1^\lambda, n, p) \to (\mathrm{pk}, \mathrm{sk})$: generates public/secret keys.
2. $\mathsf{Sign}(\mathrm{sk}, \mathrm{id}, v) \to \sigma$: signs a vector $v \in \mathbb{F}_p^n$ under file identifier $\mathrm{id}$.
3. $\mathsf{Combine}(\mathrm{pk}, \mathrm{id}, \{(\alpha_i, \sigma_i)\}_{i=1}^k) \to \sigma$: publicly computes a signature $\sigma$ on $w = \sum_{i=1}^k \alpha_i v_i$ from valid signatures $\sigma_i$ on $v_i$ under the same $\mathrm{id}$ (without $\mathrm{sk}$).
4. $\mathsf{Verify}(\mathrm{pk}, \mathrm{id}, w, \sigma) \to \{\mathsf{accept}, \mathsf{reject}\}$.

**Unforgeability (pollution resistance):** Given an oracle returning signatures on subspaces $V^{(1)}, \dots, V^{(q)}$ tagged by distinct identifiers $\mathrm{id}^{(1)}, \dots, \mathrm{id}^{(q)}$, no PPT adversary can produce a valid forgery $(\mathrm{id}^*, w^*, \sigma^*)$ with $w^* \neq 0$ such that either (a) $\mathrm{id}^* \notin \{\mathrm{id}^{(1)}, \dots, \mathrm{id}^{(q)}\}$ (new file forgery) or (b) $\mathrm{id}^* = \mathrm{id}^{(j)}$ and $w^* \notin V^{(j)}$ (subspace pollution forgery), except with negligible probability. Instantiations include pairing-based homomorphic signatures (Charles–Jain–Lauter; Boneh–Freeman–Katz–Waters) and lattice-based homomorphic signatures (Boneh–Freeman).

## Depends on

- [Bilinear groups](../../public-key/advanced-encryption-and-pairings/bilinear-groups.md)

## Proof depends on

None.

## Sources

- D. Charles, K. Jain, and K. Lauter, "Signatures for network coding", *International Journal of Information and Coding Theory* **1** (2009), 3–14, [doi:10.1504/IJICOT.2009.024044](https://doi.org/10.1504/IJICOT.2009.024044) (originally CISS 2006).
- D. Boneh, D. Freeman, J. Katz, and B. Waters, "Signing a linear subspace: signature schemes for network coding", in *PKC 2009*, Lecture Notes in Computer Science 5443, Springer, 2009, pp. 68–87, [doi:10.1007/978-3-642-00468-1_5](https://doi.org/10.1007/978-3-642-00468-1_5), Definition 1 and Definition 2.
