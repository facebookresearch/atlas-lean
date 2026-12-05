# Crash-tolerant uniform threshold quorum bound n >= 2f + 1

Over $n$ replicas tolerating up to $f$ crash failures without equivocation, there exists a uniform $q$-quorum family satisfying both nonempty pairwise intersection and availability against every set of at most $f$ silent replicas if and only if $n \ge 2f + 1$.

Let $n \ge 1$ and $f \ge 0$ be integers. There exists an integer quorum size $q \in \{1, \dots, n\}$ such that the [uniform $q$-quorum family](uniform-threshold-quorum-family.md) $\mathcal{Q}_{n,q}$ satisfies both:

1. nonempty pairwise intersection: $Q_1 \cap Q_2 \ne \emptyset$ for all $Q_1, Q_2 \in \mathcal{Q}_{n,q}$ (equivalently $2q - n \ge 1$); and
2. asynchronous availability: for every subset $F \subseteq U$ with $|F| \le f$, there exists $Q \in \mathcal{Q}_{n,q}$ with $Q \cap F = \emptyset$ (equivalently $f \le n$ and $q \le n - f$),

if and only if

$$
n \ge 2f + 1.
$$

Whenever $n \ge 2f + 1$, the admissible quorum sizes are exactly the integers $q$ in the nonempty interval $\lfloor n / 2 \rfloor + 1 \le q \le n - f$. At the tight threshold $n = 2f + 1$, the unique admissible quorum size is the simple majority $q = f + 1$.

## Proof sketch

First check the equivalence between pairwise intersection and $2q - n \ge 1$: by inclusion–exclusion, $|Q_1 \cap Q_2| = |Q_1| + |Q_2| - |Q_1 \cup Q_2| \ge 2q - n$, so $2q - n \ge 1$ implies $Q_1 \cap Q_2 \ne \emptyset$; conversely, if $2q \le n$, one can choose two disjoint subsets $Q_1, Q_2 \subseteq U$ of size $q$, violating intersection. For availability, if $f > n$ then $F = U$ leaves no nonempty disjoint subset, while for $f \le n$ avoiding an arbitrary $F$ of size $f$ leaves $n - f$ replicas and succeeds iff $q \le n - f$.

Now if such an integer $q$ exists, then $2(n - f) - n \ge 2q - n \ge 1$, giving $n \ge 2f + 1$. Conversely, if $n \ge 2f + 1$, then $f < n$ and $\lfloor n / 2 \rfloor + 1 \le n - f$, so every integer $q \in [\lfloor n / 2 \rfloor + 1, n - f]$ satisfies $1 \le q \le n$, $2q - n \ge 1$, and $q \le n - f$; at $n = 2f + 1$, both endpoints equal $f + 1$.

## Depends on

- [Uniform threshold quorum family and crash-fault quorum axioms](uniform-threshold-quorum-family.md)
- [Majority quorums intersect](../../paxos-consensus/majority-intersect.md)

## Proof depends on

- [Uniform threshold quorum family and crash-fault quorum axioms](uniform-threshold-quorum-family.md)
- [Majority quorums intersect](../../paxos-consensus/majority-intersect.md)

## Sources

- C. Dwork, N. Lynch and L. Stockmeyer, "Consensus in the Presence of Partial Synchrony", *Journal of the ACM* 35(2):288–323, 1988, [doi:10.1145/42282.42283](https://doi.org/10.1145/42282.42283), Section 4, Theorems 4.2(a) and 4.3.
- L. Lamport, "The Part-Time Parliament", *ACM Transactions on Computer Systems* 16(2):133–169, 1998, [doi:10.1145/279227.279229](https://doi.org/10.1145/279227.279229), Section 2.
