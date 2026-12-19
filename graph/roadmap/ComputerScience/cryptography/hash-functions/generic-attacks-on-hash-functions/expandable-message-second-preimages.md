# Kelsey–Schneier second preimages for long Merkle–Damgård messages

Kelsey and Schneier showed that for Merkle–Damgård hashes with an $n$-bit chaining value, second preimages of very long messages cost far less than $2^n$ work when the target's intermediate chaining values are mostly distinct, by building expandable messages from multicollisions.

**Theorem (Kelsey–Schneier, 2005).** Let $f : \{0,1\}^n \times \{0,1\}^b \to \{0,1\}^n$ be a compression function modeled as a uniformly random function, with $b \ge n$, and let $H$ be its Merkle–Damgård iteration from a fixed initial value with length padding (Merkle–Damgård strengthening), applied to messages of whole $b$-bit blocks. Let $k$ be an integer with $1 \le k \le (n-1)/2$.

(a) A $(k, k + 2^k - 1)$-expandable message, that is, a chaining value $h$ together with messages of every block length $L \in [k, k + 2^k - 1]$ that all lead from the initial value to $h$ before padding, can be constructed with an expected $O(k \cdot 2^{n/2})$ evaluations of $f$.

(b) Let $M$ be a target message of $2^k + k + 1$ blocks, with intermediate chaining values $h_1, \dots, h_{2^k + k + 1}$, all of which the attacker computes. Call positions $j \in [k+1, k + 2^k]$ eligible, and let $D \ge 1$ be the number of distinct values among the $h_j$ at eligible positions. The attacker stores these $D$ values in a table of $O(2^k)$ entries, builds an expandable message as in (a) ending at chaining value $h$, and then evaluates $f(h, B)$ on fresh inputs, that is, pairs $(h, B)$ not evaluated before. Each such evaluation hits the table with probability exactly $D/2^n$, independently of everything seen before. Hence, conditionally on $D$, a budget of $W$ fresh trials succeeds with probability $1 - (1 - D/2^n)^W$, and at least $2^b - E$ fresh blocks are available, where $E$ is the number of evaluations made before the search. The expected number of fresh trials performed until a hit or until the budget is exhausted is at most $2^n/D$. On a hit, the attacker outputs a message $M' \ne M$ of the same length with $H(M') = H(M)$. In total, conditionally on $D$, an expected $O(k \cdot 2^{n/2} + 2^n/D)$ evaluations of $f$ are made, besides the $2^k + k + 1$ evaluations that compute the $h_j$. When $D \ge 2^{k-1}$ this is $O(k \cdot 2^{n/2} + 2^{n-k+1})$, far below the $2^n$ evaluations of a generic second-preimage search for $k$ near $n/2$. No unconditional lower bound on $D$ is claimed. For structured targets (for example, a message repeating one block, whose chaining values follow a single random-mapping orbit) many eligible values can coincide.

## Expansion

Part (a) builds $k$ successive collisions: starting from the current chaining value, find a collision between a one-block message and a message of $2^{i} + 1$ blocks (a block of dummy blocks followed by one block), for $i = 0, \dots, k-1$; each costs about $2^{n/2}$ evaluations by a birthday search, plus $2^i$ evaluations for the dummy prefix. Choosing the short or long branch at each step realizes every length between $k$ and $k + 2^k - 1$.

For (b), the table stores each distinct eligible value once, with one eligible position. Each evaluation $f(h, B)$ at a fresh input is a uniform value independent of all previously seen values, so it lies in the table with probability $D/2^n$. The number of trials until a hit is therefore geometric with parameter $D/2^n$, truncated at the budget, and its expectation is at most $2^n/D$; with a budget of $W$ fresh trials the search fails with probability $(1 - D/2^n)^W$. On a hit $f(h, B) = h_j$, take the expandable-message prefix of length $j - 1$, then $B$, then blocks $j+1, \dots$ of $M$. This message has the same length as $M$, hence the same padding block, and the same final chaining value. It differs from $M$. If its first $j - 1$ blocks differed from those of $M$ this is clear. Otherwise $h = h_{j-1}$, and $B = M_j$ would make $(h, B) = (h_{j-1}, M_j)$ an input already evaluated when computing $h_j$, contradicting freshness. The number $D$ depends on the target and on $f$. For a target repeating one block, the chaining values form a single orbit of a uniform random mapping, and short cycles make $D$ small with non-negligible probability. For example, in this random-mapping model with $n = 7$ and $k = 3$ (eligible positions $4$ to $11$), the event that all eligible values lie on a cycle of length at most $3$ has probability at least $0.06856$, the probability of its sufficient subevent in which the first repeated chaining value occurs by step $4$ and closes a cycle of length at most $3$; counting also first repeats at steps $5$, $6$ and $7$ that close onto a state at or before step $4$ gives about $0.11070$ for the full event. So bounds on $D$ require assumptions on the target and are not part of this statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Merkle–Damgård iteration with length padding and the random-function model for the compression function.
- Birthday collision search and Joux multicollisions.
- Expandable messages, the number of distinct eligible chaining values, and the fresh-evaluation linking search with a table of intermediate states (success probability with a budget, and expected work).

## Depends on

- [Joux multicollisions for iterated hash functions](joux-multicollisions.md)

## Proof depends on

- [Joux multicollisions for iterated hash functions](joux-multicollisions.md)

## Sources

- J. Kelsey and B. Schneier, "Second preimages on $n$-bit hash functions for much less than $2^n$ work", Advances in Cryptology – EUROCRYPT 2005, LNCS 3494, 474–490, [https://doi.org/10.1007/11426639_28](https://doi.org/10.1007/11426639_28) (construction of expandable messages, and §4.2: the long-message second-preimage attack with its table of intermediate states).
