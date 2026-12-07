# Upper bound $\mathrm{MIP} \subseteq \mathrm{NEXP}$

Every language with a multi-prover interactive proof system is decidable in nondeterministic exponential time, $\mathrm{MIP} \subseteq \mathrm{NEXP}$, by nondeterministically guessing the exponential-size prover strategy tables.

## Statement

Every language $L \in \mathrm{MIP}$ belongs to $\mathrm{NEXP}$:

$$
\mathrm{MIP} \subseteq \mathrm{NEXP}.
$$

## Proof

Let $L \in \mathrm{MIP}$ be decided by a probabilistic polynomial-time verifier $V$ interacting with $k = \mathrm{poly}(n)$ non-communicating provers over at most $p(n)$ bits of transcript and at most $r(n)$ random coin flips on input $x$ of length $n$. Because optimal prover strategies may be taken deterministic, each prover $P_j$'s strategy is completely specified by its response table on all possible prefix transcripts of length at most $p(n)$, which has size at most $2^{O(p(n))}$. A nondeterministic exponential-time machine on input $x$ guesses the $k$ deterministic strategy tables (total size $k \cdot 2^{O(p(n))} = 2^{\mathrm{poly}(n)}$), simulates $V$ against those tables on all $2^{r(n)}$ random coin strings in time $2^{r(n)} \cdot \mathrm{poly}(n)$, and accepts if and only if the exact acceptance fraction is at least $2/3$. Completeness ensures an accepting guess when $x \in L$, and soundness ensures no guess achieves fraction $\ge 2/3$ when $x \notin L$.

## Depends on

- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)
- [The complexity class NEXP](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-04/nexp.md)

## Proof depends on

- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)
- [The complexity class NEXP](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-04/nexp.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, "Non-deterministic exponential time has two-prover interactive protocols", *Computational Complexity* 1(1):3–40, 1991, Section 2, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section 8.5, [https://doi.org/10.1017/CBO9780511804090](https://doi.org/10.1017/CBO9780511804090).
