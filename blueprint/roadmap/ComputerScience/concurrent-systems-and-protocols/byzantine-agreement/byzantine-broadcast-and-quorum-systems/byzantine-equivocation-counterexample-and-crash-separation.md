# Byzantine intersection failure at n = 3, f = 1 and tight quorum separation from crash faults

At $f = 1$ and $n = 3$, availability forces quorum size $q \le 2$, and the quorums $\{1, 2\}$ and $\{2, 3\}$ intersect solely in the single faulty node $\{2\}$—separating the $n \ge 3f + 1$ Byzantine dissemination bound from the $n \ge 2f + 1$ crash-fault bound.

Let $U = \{1, \dots, n\}$ with $n \ge 1$ and let $f \ge 0$ be an integer fault bound.

**1. Tight Byzantine quorum size at $n = 3f + 1$.** By [cardinality conditions for threshold Byzantine quorum systems](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md), a uniform $q$-quorum family $\mathcal{Q}_{n,q}$ is an $f$-dissemination quorum system ($2q - n \ge f + 1$ and $q \le n - f$) if and only if $n \ge 3f + 1$ and $\lceil (n + f + 1)/2 \rceil \le q \le n - f$. At the tight threshold $n = 3f + 1$, both endpoints collapse to a unique admissible quorum size:

$$
q = 2f + 1, \qquad 2q - n = f + 1.
$$

**2. Failure witness at $f = 1$, $n = 3$, $q = 2$.** With $U = \{1, 2, 3\}$ and $f = 1$, asynchronous availability against one silent replica requires $q \le n - f = 2$. For $q = 1$, the disjoint quorums $\{1\}$ and $\{3\}$ have empty intersection. For $q = 2$, the quorums $Q_1 = \{1, 2\}$ and $Q_2 = \{2, 3\}$ satisfy

$$
Q_1 \cap Q_2 = \{2\}, \qquad (Q_1 \cap Q_2) \setminus B = \emptyset \quad \text{for } B = \{2\}.
$$

Because $2q - n = 1 < f + 1 = 2$, the intersection contains no honest replica when node $2$ is Byzantine, breaking the honest-witness intersection invariant required by dissemination quorums (allowing a Byzantine replica $2$ to equivocate between honest replicas $1$ and $3$).

**3. Strict separation from crash-only faults.** For the same parameters $f = 1$, $n = 3$, $q = 2$, the [crash-tolerant uniform quorum bound](crash-tolerant-uniform-quorum-threshold.md) $n \ge 2f + 1 = 3$ is satisfied: $2q - n = 1 \ge 1$ and $q = 2 \le 3 - 1$, so the identical quorums $\{1, 2\}$ and $\{2, 3\}$ share node $2$ and satisfy crash-only intersection without equivocation.

## Proof sketch

For (1), substituting $n = 3f + 1$ into $\lceil (n + f + 1)/2 \rceil \le q \le n - f$ gives $\lceil (4f + 2)/2 \rceil = 2f + 1 \le q \le 2f + 1$, forcing $q = 2f + 1$ and $2q - n = f + 1$. For (2), checking $q \in \{1, 2\}$ exhausts all $q \le n - f = 2$: $q = 1$ gives $\{1\} \cap \{3\} = \emptyset$, and $q = 2$ gives $Q_1 = \{1, 2\}, Q_2 = \{2, 3\}$ with $Q_1 \cap Q_2 = \{2\} \subseteq B$. Part (3) follows immediately from [the crash-tolerant uniform quorum bound](crash-tolerant-uniform-quorum-threshold.md) at $f = 1$.

## Depends on

- [Uniform threshold quorum family and crash-fault quorum axioms](uniform-threshold-quorum-family.md)
- [Crash-tolerant uniform threshold quorum bound n >= 2f + 1](crash-tolerant-uniform-quorum-threshold.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Proof depends on

- [Crash-tolerant uniform threshold quorum bound n >= 2f + 1](crash-tolerant-uniform-quorum-threshold.md)
- [Cardinality conditions for threshold Byzantine quorum systems and masking-register safety](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md)

## Sources

- D. Malkhi and M. Reiter, "Byzantine Quorum Systems", *Distributed Computing* 11(4):203–213, 1998, [doi:10.1007/s004460050050](https://doi.org/10.1007/s004460050050), Section 5.1, Corollary 5.5 and Example 5.6.
- G. Bracha and S. Toueg, "Asynchronous Consensus and Broadcast Protocols", *Journal of the ACM* 32(4):824–840, 1985, [doi:10.1145/4221.214134](https://doi.org/10.1145/4221.214134), Section 5, Theorem 5.
- C. Dwork, N. Lynch and L. Stockmeyer, "Consensus in the Presence of Partial Synchrony", *Journal of the ACM* 35(2):288–323, 1988, [doi:10.1145/42282.42283](https://doi.org/10.1145/42282.42283), Section 4, Theorems 4.2, 4.3, and 4.4.
