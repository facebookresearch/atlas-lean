# Key-recovery experiment

Let $K,X,R$ be finite nonempty sets, and $F:K\to\mathrm{Perm}(X)$ a family of permutations. Recovery means outputting the sampled key, not another key that defines the same permutation.

Draw $k$ uniformly from $K$ and independent coins $r$ uniformly from $R$. For each $r$ the adversary is a terminating adaptive algorithm with query type $X$, reply type $X$ and output type $K$. On a forward query $x$ the challenger returns $F_k(x)$; there is no inverse oracle. Return one exactly if the algorithm's output equals $k$. Write $P_{\mathrm{rec}}(A,F)$ for this probability over $(k,r)$. This is a success rate, not success minus a baseline.

A $q$-query budget restricts the number of calls on **every** path. It does not limit the local computation between queries.

## Depends on

- [Adaptive oracle algorithm](../../oracle-algorithms/oracle-comp.md)
- [Running an oracle algorithm](../../oracle-algorithms/run.md)
- [Winning probability](../win-prob.md)
- [Query bound](../../oracle-algorithms/is-query-bounded.md)

## Proof depends on

None.

## Sources

- [Bellare and Rogaway, *Introduction to Modern Cryptography*, §4.7, Definition 4.12](https://web.cs.ucdavis.edu/~rogaway/classes/227/spring05/book/main.pdf) (forward-oracle key recovery).
- [Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6](https://toc.cryptobook.us/book.pdf), §4.7.2, Attack Game 4.4, specialized to finite uniform coins.
