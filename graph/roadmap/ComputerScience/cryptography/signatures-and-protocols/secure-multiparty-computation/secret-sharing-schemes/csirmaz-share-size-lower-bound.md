# Csirmaz lower bound on share size

Csirmaz constructed access structures on $n$ parties for which every secret-sharing scheme gives some party a share about $n/\log n$ times longer than the secret, using only Shannon information inequalities.

**Theorem (Csirmaz, 1997).** For infinitely many $n$ there is an access structure $\Gamma_n$ on $n$ parties such that every perfect secret-sharing scheme realizing $\Gamma_n$ satisfies $\sum_{p} H(S_p) \ge \Omega(n^2 / \log n) \cdot H(S)$ and hence $\max_p H(S_p) \ge \Omega(n / \log n) \cdot H(S)$, where $S$ is the secret and $S_p$ is party $p$'s share, with $H$ denoting Shannon entropy. Moreover, any lower bound provable using only Shannon-type inequalities (polymatroid arguments) is at most $O(n)$ times the secret size for every access structure on $n$ parties.

## Expansion

Model the entropies of share sets as a polymatroid normalized by the secret entropy; perfect secrecy and reconstruction give, for authorized sets $A$ and unauthorized sets $B$, the relations $f(A \cup B) - f(B) \ge 1$ in suitable configurations. Choose an access structure built from a chain of nested sets so that repeated application of submodularity forces the total entropy to grow like $n^2/\log n$. The upper limit on Shannon-type bounds follows by exhibiting a polymatroid of total rank $O(n^2)$ satisfying all the constraints.

Key unstated prerequisites needed before this node is ready for formalization:

- Perfect secret-sharing schemes and entropy of shares.
- Polymatroids and Shannon-type information inequalities.
- Access structures defined by nested set families.

## Depends on

- [Secret sharing for every monotone access structure](generic-construction-for-access-structures.md)

## Proof depends on

- [Secret sharing for every monotone access structure](generic-construction-for-access-structures.md)

## Sources

- L. Csirmaz, "The Size of a Share Must Be Large", J. Cryptology 10(4) (1997), 223–231, [https://doi.org/10.1007/s001459900029](https://doi.org/10.1007/s001459900029) (main lower-bound theorem).
