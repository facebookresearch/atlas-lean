# Fagin-Lotem-Naor: the threshold algorithm is instance optimal

For combining graded lists under a monotone aggregation function, the threshold algorithm is instance optimal among correct algorithms making no wild guesses: on every database its access cost is within a constant factor of theirs, with optimality ratio m + m(m-1)c_R/c_S.

**Theorem (Fagin, Lotem and Naor, 2003).** A database consists of $N \ge 1$ objects and $m \ge 1$ lists, list $i$ giving each object a grade in $[0, 1]$ and listing the objects in nonincreasing order of grade (ties in arbitrary order). An algorithm may perform sorted access (read the next entry of a list) at cost $c_S > 0$ and random access (look up the grade of a given object in a list) at cost $c_R > 0$; its cost on a database is $c_S$ times its number of sorted accesses plus $c_R$ times its number of random accesses. Let $t : [0, 1]^m \to [0, 1]$ be monotone and $1 \le k \le N$. An algorithm is *correct* if it outputs $k$ objects such that no other object has a strictly higher aggregate grade, and it makes *wild guesses* if it performs a random access on an object not previously seen under sorted access. Then the threshold algorithm (TA) is correct for every monotone $t$, and it is instance optimal over the class $\mathcal A$ of correct algorithms that make no wild guesses: there are constants $c$ and $c'$, depending only on $m$, $c_R$ and $c_S$, such that for every database $D$ and every $A \in \mathcal A$, $\mathrm{cost}(\mathrm{TA}, D) \le c \cdot \mathrm{cost}(A, D) + c'$, and TA achieves the optimality ratio $c = m + m(m-1) c_R / c_S$. The paper shows moreover that, for strict aggregation functions, this ratio is the best possible among deterministic algorithms in $\mathcal A$, in the regime of databases and algorithms specified there.

## Expansion

TA performs sorted access in parallel on all lists, determines by random accesses the remaining grades of every newly seen object, and stops when $k$ seen objects have aggregate grade at least the threshold $t(\underline{x}_1, \dots, \underline{x}_m)$ of the last grades seen; correctness is the result on main. For instance optimality, if $A \in \mathcal A$ performs $s$ sorted accesses in total on $D$, then TA stops by sorted-access depth $s$ on every list: otherwise one constructs a database agreeing with $D$ on every entry $A$ accessed, in which an object $A$ never saw (it makes no wild guesses) has aggregate grade above one of $A$'s outputs, contradicting correctness of $A$. Hence TA makes at most $m s$ sorted accesses and, for each of them, at most $m - 1$ random accesses, so $\mathrm{cost}(\mathrm{TA}) \le m s\, c_S + m (m-1) s\, c_R \le (m + m(m-1) c_R / c_S)\, \mathrm{cost}(A)$, up to the additive constant from the bounded overshoot; the lower bound for strict $t$ is an adversary argument.

Key unstated prerequisites needed before this node is ready for formalization:

- The middleware cost model with sorted and random accesses, total access cost and the notion of wild guesses.
- The threshold algorithm and its correctness for monotone aggregation functions.
- The adversary argument establishing instance optimality and the lower bound on the optimality ratio.

## Depends on

- [Correctness of the threshold algorithm for top-k aggregation](correctness-of-the-threshold-algorithm-for-top-k-aggregation.md)

## Proof depends on

- [Correctness of the threshold algorithm for top-k aggregation](correctness-of-the-threshold-algorithm-for-top-k-aggregation.md)

## Sources

- R. Fagin, A. Lotem and M. Naor, "Optimal aggregation algorithms for middleware", Journal of Computer and System Sciences 66(4) (2003), pp. 614–656, [doi:10.1016/S0022-0000(03)00026-6](https://doi.org/10.1016/S0022-0000%2803%2900026-6) (the instance-optimality theorem for TA, its optimality ratio and the matching lower bound for strict aggregation functions).
