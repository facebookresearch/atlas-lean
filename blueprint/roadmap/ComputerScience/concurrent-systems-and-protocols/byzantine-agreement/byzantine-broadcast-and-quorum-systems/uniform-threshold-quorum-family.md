# Uniform threshold quorum family and crash-fault quorum axioms

The uniform $q$-quorum family over $n$ replicas consists of all subsets of size $q$ and captures crash-tolerant quorum safety via nonempty pairwise intersection alongside asynchronous availability against $f$ silent replicas.

Let $U$ be a finite set of $|U| = n \ge 1$ replicas, let $f \ge 0$ be an integer fault bound, and let $q \in \{1, \dots, n\}$. The *uniform $q$-quorum family* over $U$ is

$$
\mathcal{Q}_{n,q} = \{Q \subseteq U : |Q| = q\}.
$$

**Crash-only safety intersection.** Every pair of quorums $Q_1, Q_2 \in \mathcal{Q}_{n,q}$ has nonempty intersection ($Q_1 \cap Q_2 \ne \emptyset$).

**Asynchronous availability ($f$-fault liveness).** For every subset $F \subseteq U$ of at most $f$ silent or faulty replicas, there exists a quorum $Q \in \mathcal{Q}_{n,q}$ disjoint from $F$ ($Q \cap F = \emptyset$).

## Depends on

- [Quorum system](../../paxos-consensus/quorum-system.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Proof depends on

- [Quorum system](../../paxos-consensus/quorum-system.md)

## Expansion

Derived here, not stated by the cited sources: by inclusion–exclusion, $|Q_1 \cap Q_2| \ge 2q - n$, and two disjoint $q$-subsets exist when $2q \le n$, so pairwise intersection is equivalent to $2q - n \ge 1$; for $f \le n$, availability is equivalent to $q \le n - f$. When Byzantine equivocation is permitted, stronger intersection conditions apply, such as $2q - n \ge f + 1$ for dissemination quorums; see [cardinality conditions for threshold Byzantine quorum systems](cardinality-conditions-for-threshold-byzantine-quorum-systems-and-masking-regist.md).

## Sources

- D. Malkhi and M. Reiter, "Byzantine Quorum Systems", *Distributed Computing* 11(4):203–213, 1998, [doi:10.1007/s004460050050](https://doi.org/10.1007/s004460050050), Section 5.1.
- L. Lamport, "The Part-Time Parliament", *ACM Transactions on Computer Systems* 16(2):133–169, 1998, [doi:10.1145/279227.279229](https://doi.org/10.1145/279227.279229), Section 2.
