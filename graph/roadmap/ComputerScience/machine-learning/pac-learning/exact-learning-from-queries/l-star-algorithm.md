# Angluin's L* algorithm

For a fixed known finite alphabet $\Sigma$, let a minimally adequate teacher present an
unknown regular language $U$ over $\Sigma$. The learner $L^*$ maintains an observation table
$(S,E,T)$. Start with $S=E=\{\varepsilon\}$, where $\varepsilon$ is the empty word. Fill $T$
by asking for membership of $\varepsilon$ and of each letter. After every change to $S$ or
$E$, ask for membership of each word in $(S\cup S\Sigma)E$ whose value is still missing.
Record $1$ for yes and $0$ for no. Juxtaposition denotes concatenation.

While the table fails either consistency or closure, perform these tests in order:

1. If the table is inconsistent, choose $s,t\in S$ with equal rows, a letter $a\in\Sigma$
   and a column $e\in E$ for which $T(sae)\ne T(tae)$. Insert $ae$ into $E$.
2. If the current table is not closed, choose $s\in S$ and $a\in\Sigma$ such that
   $\operatorname{row}(sa)$ differs from every row indexed by $S$. Insert $sa$ into $S$.

When both tests pass, submit the table's acceptor $M(S,E,T)$ as an equivalence query.
On yes, return this automaton and stop. On a counterexample $w$, insert $w$ and all its
prefixes into $S$, update the table and resume the loop.

## Depends on

- [Deterministic automata on words](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md)
- [Regular languages](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Minimally adequate teacher for a regular language](minimally-adequate-teacher.md)
- [Observation table for a regular language](observation-table.md)
- [Row of an observation table](observation-table-row.md)
- [Consistent observation table](consistent-observation-table.md)
- [Closed observation table](closed-observation-table.md)
- [Acceptor of a closed and consistent observation table](observation-table-acceptor.md)

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Information and Computation 75(2) (1987), 87–106, §2.2, pp. 93–94, Figure 1. <https://doi.org/10.1016/0890-5401(87)90052-6>
