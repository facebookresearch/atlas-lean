# School choice with majority quotas and minority reserves

Let $S$ and $C$ be finite disjoint sets of students and schools. Each student $s \in S$ has a strict preference $\succ_s$ over $C \cup \{s\}$, where $s$ stands for the student's outside option; school $c$ is acceptable to $s$ if $c \succ_s s$. Each school $c \in C$ has a strict priority order $\succ_c$ over all of $S$ (every student is acceptable to every school) and a capacity $q_c$, a nonnegative integer, with $\sum_{c \in C} q_c \ge |S|$. Students are partitioned as $S = S^m \cup S^M$ into minority and majority students. Majority quotas $q^M = (q^M_c)_{c \in C}$ and minority reserves $r^m = (r^m_c)_{c \in C}$ are nonnegative integers with $q^M_c \le q_c$ and $r^m_c \le q_c$; the source counts them as numbers of seats without naming their type.

A *matching* is a quota-feasible many-to-one [assignment](../../stable-matching-mechanisms-and-incentives/assignment.md) of students to schools: each student gets one school or her outside option, and school $c$ gets at most $q_c$ students. It is *individually rational* if $\mu(s) \succeq_s s$ for every student. A matching $\mu$ *Pareto dominates* $\nu$ if $\mu(s) \succeq_s \nu(s)$ for all $s \in S$, strictly for at least one $s$; it *Pareto dominates $\nu$ for minorities* if this holds over $S^m$ instead of $S$.

Stability under three policies:

- **No affirmative action:** [pairwise stability](../../stable-matching-mechanisms-and-incentives/is-stable.md) of the assignment, for the schools' priorities and with every student acceptable to every school.
- **Majority quotas $q^M$:** a matching is feasible if $|\mu(c) \cap S^M| \le q^M_c$ for every $c$; it is stable if it is feasible, individually rational, and for every student $s$ and school $c$ with $c \succ_s \mu(s)$ either (i) $|\mu(c)| = q_c$ and $s' \succ_c s$ for all $s' \in \mu(c)$, or (ii) $s \in S^M$, $s' \succ_c s$ for all $s' \in \mu(c) \cap S^M$, and $|\mu(c) \cap S^M| = q^M_c$.
- **Minority reserves $r^m$:** a matching is stable if it is individually rational and for every student $s$ and school $c$ with $c \succ_s \mu(s)$ we have $|\mu(c)| = q_c$ and either (i) $s \in S^m$ and $s' \succ_c s$ for all $s' \in \mu(c)$; or (ii) $s \in S^M$, $|\mu(c) \cap S^m| > r^m_c$ and $s' \succ_c s$ for all $s' \in \mu(c)$; or (iii) $s \in S^M$, $|\mu(c) \cap S^m| \le r^m_c$ and $s' \succ_c s$ for all $s' \in \mu(c) \cap S^M$.

Under minority reserves a majority student cannot claim a seat held by a lower-priority minority student while that school has at most its reserve of minority students.

## Remarks

A formal development of this model adds to condition (i) of stability under minority reserves the clause "$|\mu(c) \cap S^m| \ge r^m_c$ or $\mu(c) \subseteq S^m$". With condition (i) as the source prints it, the student-proposing deferred acceptance algorithm with minority reserves need not give every student her best outcome among the stable matchings, as the source's Proposition 1 states (see the expansion).

## Depends on

- [Assignment](../../stable-matching-mechanisms-and-incentives/assignment.md)
- [Is Stable](../../stable-matching-mechanisms-and-incentives/is-stable.md)

## Proof depends on

None: a definition has no proof.

## Expansion

Take two schools $c$ and $c'$ with $q_c = r^m_c = 1$, $q_{c'} = 1$ and $r^m_{c'} = 0$, a minority student $s$ and a majority student $t$ with $t \succ_c s$, both of whom rank $c$ first and $c'$ second. The matching $\mu$ with $\mu(c) = \{t\}$ and $\mu(c') = \{s\}$ is individually rational, and the pair $(c, s)$ satisfies condition (i) as printed, so $\mu$ is stable under the minority reserves in the source's sense. Deferred acceptance with minority reserves gives $c$ to $s$ and $c'$ to $t$, which $t$ likes less than $\mu$. With the added clause, $(c, s)$ blocks $\mu$, since $c$ holds no minority student.

## Sources

- Isa E. Hafalir, M. Bumin Yenmez and Muhammed A. Yildirim, "Effective affirmative action in school choice", Theoretical Economics 8 (2013), 325–363, Section 2. <https://doi.org/10.3982/TE1135>
