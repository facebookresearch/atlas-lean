# Student optimality among matchings without justified envy

In a [school-choice problem](school-choice-model.md) with finitely many students and schools, run [student-proposing deferred acceptance](../many-to-one-matching/manipulation-by-colleges-in-stable-mechanisms/the-student-optimal-stable-mechanism.md) with each school ranking all students in priority order above an empty seat. Write $\mu^\star$ for the resulting student-optimal stable matching: every student weakly prefers it to every stable matching.

The comparison extends to **every other matching** $\nu$ that eliminates [justified envy](blocking-pairs.md), even if it wastes seats or assigns a student to an unacceptable school. That is, $\mu^\star$ Pareto-dominates $\nu$ for the students in the weak sense: for each student $s$, either $\mu^\star(s) = \nu(s)$ or $s$ strictly prefers $\mu^\star(s)$ to $\nu(s)$. Staying unassigned counts as an outcome in this comparison, and schools may have capacity zero.

## Depends on

- [The school-choice model and stability](school-choice-model.md)
- [Blocking pairs: waste and justified envy](blocking-pairs.md)
- [The student-optimal stable mechanism](../many-to-one-matching/manipulation-by-colleges-in-stable-mechanisms/the-student-optimal-stable-mechanism.md)
- [Ranking an empty seat last](../rural-hospitals-theorem/single-ranked-last.md)

## Proof depends on

- [Rejection under responsive choice](rejection-under-responsive-choice.md)
- [Student-proposing deferred acceptance by rounds and by seats](rounds-and-seats.md)
- [Stability of resident deferred acceptance](../stable-matching-mechanisms-and-incentives/resident-da-stable.md)
- [Optimality of resident deferred acceptance among stable assignments](../stable-matching-mechanisms-and-incentives/resident-da-optimal.md)

## Sources

- School Choice: A Mechanism Design Approach — Abdulkadiroglu and Sonmez, AER 93 (2003); read in the Columbia University Department of Economics Discussion Paper 0203-18 version (July 2003), Section II.A, Proposition 1.

The paper is credited here only for the notion of justified envy; its Proposition 1, which it attributes to Gale and Shapley, is the comparison that this page extends. The result as stated above, for the linked school-choice model with an outside option, arbitrary nonnegative capacities and matchings $\nu$ that may be wasteful or not individually rational, is derived here.
