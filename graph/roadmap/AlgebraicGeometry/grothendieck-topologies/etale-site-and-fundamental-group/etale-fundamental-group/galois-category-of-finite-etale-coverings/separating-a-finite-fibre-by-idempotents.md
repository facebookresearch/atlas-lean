# Separating the points of a finite fibre by idempotents

Let $R$ be a commutative ring, $S$ a commutative $R$-algebra finite as an $R$-module and
$\mathfrak p$ a prime of $R$. There are an étale $R$-algebra $R'$ and a prime $P$ of $R'$
over $\mathfrak p$ such that the induced map of residue fields
$\kappa(\mathfrak p)\to\kappa(P)$ is an isomorphism and the following holds.

Write $B=R'\otimes_R S$. For some integer $n\geq 0$ there are idempotents
$e_1,\ldots,e_n,e_*$ in $B$ with pairwise products zero and sum $1$, and primes
$Q_1,\ldots,Q_n$ of $B$ over $P$, such that:

- $e_i\notin Q_i$ for each $1\leq i\leq n$;
- for every prime $Q$ of $B$ over $P$, one has $e_*\in Q$, and for each $1\leq i\leq n$,
  if $e_i\notin Q$ then $Q=Q_i$.

Here lying over a prime means contracting to that prime. The extra idempotent $e_*$ need
not be nonzero. For $n=0$ it is $1$ and there are no primes over $P$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq` in
  `Mathlib/RingTheory/Etale/QuasiFinite.lean`, lines 609–619, with
  `CompleteOrthogonalIdempotents` in `Mathlib/RingTheory/Idempotents.lean`, lines 52–54 and 129–130.
