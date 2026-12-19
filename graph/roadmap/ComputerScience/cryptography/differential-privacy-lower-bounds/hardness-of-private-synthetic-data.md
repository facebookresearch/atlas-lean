# PCPs and hardness of generating private synthetic data

Ullman and Vadhan proved that, assuming one-way functions, no efficient differentially private algorithm can produce synthetic data preserving all 2-way marginals, by combining digital signatures with probabilistically checkable proofs.

**Theorem (Ullman–Vadhan, 2011).** Assume one-way functions exist. There is no polynomial-time $(\varepsilon, \delta)$-differentially private algorithm, with $\varepsilon$ a small enough constant and $\delta$ negligible (or $o(1/n)$), that given a database $D \in (\{0,1\}^d)^n$ outputs a synthetic database $\hat D \in (\{0,1\}^d)^{\hat n}$ such that for every $2$-way marginal query $q_{i,j,b,c}(x) = [x_i = b \wedge x_j = c]$ the fractions of rows of $D$ and $\hat D$ satisfying $q$ differ by at most a sufficiently small constant $\alpha$. In contrast, inefficient differentially private algorithms achieving this accuracy exist when $n$ is polynomial in $d$.

## Expansion

Encode each database row as a valid message–signature pair written as a satisfying assignment of a constant-query probabilistically checkable proof (with suitable local decodability) for the statement "the signature verifies". Preserving all $2$-way marginals forces the synthetic data to contain rows that satisfy almost all local PCP constraints, from which a valid signature can be decoded. Since differential privacy implies that some output row is not determined by any single input row, such a row yields a forgery.

Key unstated prerequisites needed before this node is ready for formalization:

- Differential privacy and synthetic data for marginal queries.
- Digital signatures from one-way functions.
- Probabilistically checkable proofs with local decoding.

## Depends on

- [Differential privacy](../differential-privacy/differentially-private.md)

## Proof depends on

- [Differential privacy](../differential-privacy/differentially-private.md)
- [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md)

## Sources

- J. Ullman and S. Vadhan, "PCPs and the Hardness of Generating Private Synthetic Data", Theory of Cryptography – TCC 2011, LNCS 6597, 400–416, [https://doi.org/10.1007/978-3-642-19571-6_24](https://doi.org/10.1007/978-3-642-19571-6_24) (main hardness theorem for 2-way marginals).
