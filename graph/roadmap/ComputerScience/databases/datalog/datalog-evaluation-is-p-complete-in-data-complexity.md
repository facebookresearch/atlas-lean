# Datalog evaluation is PTIME-complete in data complexity

A Datalog query $q = (\Pi, R)$ over a countable domain of constant identifiers consists of a Datalog program
$\Pi$ whose rules have nonempty bodies and heads containing only variables, each occurring in the rule body,
with disjoint extensional and intensional relation names, together with an intensional relation name $R$ of
$\Pi$. On a finite database $D$ over the extensional relation names of $\Pi$, it returns
$q(D) = \{\bar a : R(\bar a) \in \Pi(D)\}$, where $\Pi(D)$ is the least model of $\Pi$ containing $D$. For a
fixed Datalog query $q = (\Pi, R)$, encode pairs $(D, \bar a)$ as self-delimiting lists of tuples of
binary constant identifiers, with validation, parsing and construction in logarithmic space. Here $D$
is a finite database over the extensional relation names of $\Pi$. Preserve constant names so that
every constant occurring in $\Pi$ keeps its fixed identity across all input databases, rather than
renaming $\mathrm{Dom}(D)$ per database. The tuple $\bar a$ has length $\mathrm{ar}(R)$ (the empty
tuple when $\mathrm{ar}(R) = 0$). The binary decision problem $q$-Evaluation accepts a bitstring $x$
exactly when $x$ decodes under this encoding to such a pair $(D, \bar a)$ with $\bar a \in q(D)$,
and rejects every bitstring that does not decode.

Datalog evaluation is $\mathrm{PTIME}$-complete ($\mathrm{P}$-complete) in data complexity: for every fixed
Datalog query $q$, the decision problem $q$-Evaluation belongs to $\mathrm{P}$; and there exists a fixed
Datalog query $q$ for which $q$-Evaluation is $\mathrm{P}$-hard under log-space many-one reductions.

## Depends on

- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)
- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Decoding function of a bitstring encoding](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bit-decode.md)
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

- E. Dantsin, T. Eiter, G. Gottlob and A. Voronkov, *Complexity and Expressive Power of Logic Programming*, ACM Computing Surveys 33(3) (2001), 374-425, doi:10.1145/502807.502810 (journal edition not read; unverified); read in the authors' copy at <https://kr.tuwien.ac.at/staff/eiter/et-archive/files/acm-cs.ps.gz>, Section 2.3 (pp. 8-9, Datalog syntax, semantics, and data complexity), Section 3.3 (pp. 13-14, logarithmic-space reductions and P-completeness), Section 4.1-4.2 (Lemma 4.1 and Theorem 4.2, pp. 14-18), and Section 4.3, Theorem 4.4 (p. 18, printed pages of the 67-page authors' copy).
- M. Krötzsch, *Modern Datalog: Concepts, Methods, Applications*, in *Joint Proceedings of the 20th and 21st Reasoning Web Summer Schools (RW 2024 & RW 2025)*, OASIcs Vol. 138, Schloss Dagstuhl (2025), Article 7, pp. 7:1-7:41, doi:10.4230/OASIcs.RW.2024/2025.7 (open access at <https://drops.dagstuhl.de/storage/01oasics/oasics-vol138-rw2024+rw2025/OASIcs.RW.2024-2025.7/OASIcs.RW.2024-2025.7.pdf>), Section 4.1-4.2 (Definitions 6, 11, 13, 15-17, 20 and Note 8, pp. 7:11-7:15) and Theorem 19 (pp. 7:14-7:15).
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community/blob/9f403e4f8bb14eccca301eda2feafe90179b98df/pdm-public.pdf>, Definition 35.1 (p. 319), Definition 35.16 and Proposition 35.17 (p. 327), the combined-complexity fixpoint analysis (pp. 337-338), Theorem 37.2 with its proof (pp. 342-343), and Appendix B (pp. 611-612).
