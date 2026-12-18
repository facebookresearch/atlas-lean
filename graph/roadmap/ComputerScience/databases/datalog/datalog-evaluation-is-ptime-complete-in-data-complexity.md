# Datalog evaluation is PTIME-complete in data complexity

A Datalog query $q = (\Pi, R)$ consists of a Datalog program $\Pi$ whose rules have nonempty bodies and heads
containing only variables, each occurring in the rule body (Arenas et al., Definition 35.1), together with an
intensional relation name $R$ of $\Pi$. On a finite database $D$ over the extensional relation names of $\Pi$,
it returns $q(D) = \{\bar a : R(\bar a) \in \Pi(D)\}$, where $\Pi(D)$ is the least model of $\Pi$ containing
$D$. For a fixed Datalog query $q = (\Pi, R)$, the decision problem $q$-Evaluation takes as input a finite
database $D$ over the extensional relation names of $\Pi$ and a tuple $\bar a$ of elements from
$\mathrm{Dom}(D)$ of arity $\mathrm{ar}(R)$ (the empty tuple when $\mathrm{ar}(R) = 0$), under a standard
binary encoding, and asks whether $\bar a \in q(D)$.

Datalog evaluation is $\mathrm{PTIME}$-complete ($\mathrm{P}$-complete) in data complexity: for every fixed
Datalog query $q$, the decision problem $q$-Evaluation belongs to $\mathrm{P}$; and there exists a fixed
Datalog query $q$ for which $q$-Evaluation is $\mathrm{P}$-hard under log-space many-one reductions.

## Depends on

- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Log-space many-one reductions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

- [Least model equals least fixpoint for Datalog](least-model-equals-least-fixpoint-for-datalog.md)
- [The Monotone Circuit Value Problem is P-complete](../../../TheoryOfComputation/completeness-other-classes/circuit-value-problem/monotone-circuit-value-problem-is-p-complete.md)
- [Log-space many-one reductions are transitive](../../../TheoryOfComputation/complexity-classes/space-and-time-complexity/log-space-many-one-reductions-are-transitive.md)

## Related topics

- [The Circuit Value Problem is P-complete](../../../TheoryOfComputation/completeness-other-classes/circuit-value-problem/cvp-p-complete.md)
- [Datalog evaluation is EXPTIME-complete in combined complexity](datalog-evaluation-is-exptime-complete.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 35.1 (p. 319), Definition 35.16 and Proposition 35.17 (p. 327), the combined-complexity fixpoint analysis (pp. 337-338), Theorem 37.2 with its proof (pp. 342-343), Appendix B (pp. 611-612) and Appendix C (pp. 615-617).
