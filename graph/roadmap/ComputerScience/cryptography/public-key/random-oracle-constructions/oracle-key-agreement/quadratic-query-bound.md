# A quadratic query bound for guessing Bob’s output

Consider a two-party key agreement protocol with a shared random oracle $H$ at a fixed security parameter. The oracle is a function from $\{0,1\}^\ell$ to $\{0,1\}^\ell$ for a fixed length $\ell\ge 1$, drawn once, uniformly from all such functions and independently of the parties’ private random tapes.

Let $n$ be a positive integer bounding the number of queries of **each** party in every execution. Suppose their outputs satisfy $\Pr[s_A=s_B]\ge\rho$. For every $0<\delta<\rho$ there is a passive eavesdropper making $O(n^2/\delta^2)$ queries to that same oracle such that

$$\Pr[s_E=s_B]\ge\rho-\delta.$$

The eavesdropper gets only the public transcript and oracle access. Its cost is measured in queries, not running time. The probabilities average over the choice of oracle and the parties’ private randomness, including any randomness used by the eavesdropper in its guess.

## Depends on

- [Key agreement with a shared oracle](oracle-protocol.md)
- [The random oracle model](../the-random-oracle-model.md)
- [The law of the random tape](../../../security-games/asymptotic-security/tape-law.md)
- [Adaptive oracle algorithms](../../../security-games/oracle-algorithms/oracle-comp.md)
- [Queries of an oracle algorithm](../../../security-games/oracle-algorithms/queries.md)
- [Query bound](../../../security-games/oracle-algorithms/is-query-bounded.md)

## Proof depends on

- [Statistical distance bounds advantage](../../../security-games/games-and-advantages/advantage-map-le-dist.md)
- [Markov's inequality](../../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [The eavesdropper that learns likely queries makes few queries on average](likely-query-eavesdropper-query-count.md), for the query count
- The success estimates for the eavesdropper that learns likely queries, including the bound for missed common queries (Barak and Mahmoody, Lemmas 3.4–3.6).

## Expansion

- The query count of the eavesdropper that learns likely queries has [its page](likely-query-eavesdropper-query-count.md). State the success estimates for that eavesdropper, including the bound for missed common queries, and the way it turns its view into a guess for $s_B$ (Barak and Mahmoody, Construction 3.3 and Lemmas 3.4–3.6), on their own pages and link them under Proof depends on.

## Remarks

The source's claims beyond the statement above. Barak and Mahmoody, arXiv:0801.3669v4, Definition 2.2, Remark 2.3 and Theorem 3.1 (pp. 8–11), state the bound for every random oracle whose answer at each input is independent of its answers at all other inputs, with each probability $\Pr[H(x)=y]$ rational and only finitely many inputs queried, and Theorem 3.1 gives an eavesdropper making at most $400\,n_An_B/\delta^2$ queries when the parties make at most $n_A$ and $n_B$ queries. The arXiv listing of that revision gives no journal reference.

## Sources

- B. Barak and M. Mahmoody, [*Merkle’s Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on any Key Agreement from Random Oracles*](https://arxiv.org/pdf/0801.3669v4), arXiv:0801.3669v4, 2019, Theorem 1.2 (§1.1, p. 3) for both bounds, applied to a uniformly random function, a special case of Definition 2.2 (pp. 8–9); Definition 2.2, Remark 2.3 and Theorem 3.1 (pp. 8–11) for the Remarks; §3, especially Theorem 3.1, Construction 3.3 and Lemmas 3.4–3.6 (pp. 11–23), for the information available and the proof. Section 1.1 identifies the original publication as [BMG09].
- B. Barak and M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal: An $O(n^2)$-Query Attack on Any Key Exchange from a Random Oracle*, CRYPTO 2009, pp. 374–390 (not read; unverified).
