# The eavesdropper that learns likely queries makes few queries on average

Fix $\ell\ge1$ and let the oracle $H:\{0,1\}^\ell\to\{0,1\}^\ell$ be drawn uniformly from all such functions, independently of the private random tapes, as in the [random oracle model](../the-random-oracle-model.md). Run a [key agreement protocol with this shared oracle](oracle-protocol.md) at one security parameter, with $r$ public messages $m_1,\ldots,m_r$, each a finite bit string. Suppose that each private tape takes only finitely many values, and that in every execution Alice queries at most $n_A$ points and Bob at most $n_B$ points. Let $Q$ be the set of the points that Alice or Bob queries in the whole execution.

An eavesdropper's *view* is the list of what she has received so far, in order: the public messages and the pairs $(x,H(x))$ for her own queries $x$. She starts with the empty view, before $m_1$. She makes one decision at each *stage*: a stage takes place at the start, right after she receives a message, and right after she receives the answer to a query, and at no other time; in particular, no stage takes place while she waits. The view grows by one entry between two stages, so for every list $v$ at most one stage has the view $v$. Let $E_v$ be the event that some stage has the view $v$.

For $0<\varepsilon\le1$, the *eavesdropper that learns likely queries with threshold $\varepsilon$* decides as follows at a stage with the view $v$. If some point $x$ that is not queried in $v$ satisfies

$$
\Pr[x\in Q\mid E_v]\ge\varepsilon,
$$

she queries the least such $x$ in lexicographic order, and $(x,H(x))$ is appended to her view; otherwise she waits for the next message, or stops if $m_r$ was received.

Let $N$ be the total number of her queries. Then

$$
\mathbb E[N]\le\frac{n_A+n_B}{\varepsilon},\qquad \Pr[N\ge t]\le\frac{n_A+n_B}{\varepsilon\,t}\quad(t>0).
$$

The probabilities are over the oracle and both private tapes. This bounds her number of queries only; it says nothing about how well she guesses the key.

## Depends on

- [Key agreement with a shared oracle](oracle-protocol.md)
- [The random oracle model](../the-random-oracle-model.md)
- [Queries of an oracle algorithm](../../../security-games/oracle-algorithms/queries.md)

## Proof depends on

- [Markov's inequality](../../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

The statement and its proof are derived here. No further steps need pages. It remains to compare the eavesdropper with the one of the arXiv version below and its query bound.

## Sources

- B. Barak and M. Mahmoody, [*Merkle’s Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on any Key Agreement from Random Oracles*](https://arxiv.org/pdf/0801.3669v4), arXiv:0801.3669v4, 2019, §3, Construction 3.3, for the eavesdropper that learns likely queries. This locator refers to the longer arXiv version.
- B. Barak and M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal: An $O(n^2)$-Query Attack on Any Key Exchange from a Random Oracle*, CRYPTO 2009, pp. 374–390 (not read; unverified), the published proceedings version, for bibliographic credit only.
- The statement in this form and its proof are derived here.
