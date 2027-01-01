# Stable improvement cycles

With weak school priorities, a stable matching is student-optimal among stable matchings exactly when it admits no stable improvement cycle; executing such cycles from deferred acceptance with arbitrary tie-breaking reaches a student-optimal stable matching.

**Setting.** A school choice problem has finite sets of students and schools, capacities $q_s\geq1$, weak priorities $\succsim_s$ and strict student preferences. Stability and [stable improvement cycles](stable-improvement-cycle.md) are as defined there. A stable matching $\mu$ is student-optimal stable if there is no other stable matching $\nu$ that every student weakly prefers to $\mu$ and some student strictly prefers.

**Theorem (Erdil and Ergin 2008).** A stable matching is student-optimal stable if and only if it admits no stable improvement cycle.

**Corollary.** Starting from the outcome of student-proposing deferred acceptance under any tie-breaking of the weak priorities, and executing stable improvement cycles as long as one exists, yields a student-optimal stable matching after finitely many steps.

## Expansion

- Executing a stable improvement cycle preserves stability and strictly improves the students in the cycle, so a student-optimal stable matching has none.
- Conversely, if a stable $\nu$ Pareto dominates a stable $\mu$, consider the students who strictly gain and the directed graph pointing each to a highest-priority desirer of her current $\mu$-school; show it contains a cycle that is a stable improvement cycle of $\mu$.
- Termination of the corollary follows since each execution strictly improves some students and no student ever becomes worse off.

## Depends on

- [Stable improvement cycle](stable-improvement-cycle.md)

## Proof depends on

- [Stable improvement cycle](stable-improvement-cycle.md)

## Sources

- A. Erdil and H. Ergin, What's the Matter with Tie-Breaking? Improving Efficiency in School Choice, American Economic Review 98(3) (2008) 669-689: [doi:10.1257/aer.98.3.669](https://doi.org/10.1257/aer.98.3.669).
