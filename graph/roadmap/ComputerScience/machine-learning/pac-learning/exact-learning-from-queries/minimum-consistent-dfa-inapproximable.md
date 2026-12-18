# Minimum consistent DFA is hard to approximate

Pitt and Warmuth proved that, unless P equals NP, no polynomial-time algorithm can find a deterministic finite automaton consistent with a labeled sample whose size is within any polynomial of the minimum.

**Theorem (Pitt–Warmuth, 1993).** A sample over the alphabet $\{0, 1\}$ is a finite set of words, each labeled accept or reject, in which no word receives both labels; it is consistent with a DFA if the DFA accepts exactly the words labeled accept. For a sample $S$ let $\mathrm{opt}(S)$ be the minimum number of states of a DFA consistent with $S$. Assume $\mathrm{P} \ne \mathrm{NP}$. Then for every constant $k \ge 1$ there is no polynomial-time algorithm that, given a sample $S$, outputs a DFA consistent with $S$ having at most $\mathrm{opt}(S)^k$ states.

## Expansion

Pitt and Warmuth give an approximation-preserving reduction from graph coloring (whose chromatic number is hard to approximate within large factors by the PCP-based results available to them, or via their own iterated construction) to the minimum consistent DFA problem. Vertices are encoded by words, and the sample forces any consistent DFA with few states to induce a proper coloring with few colors, while a proper coloring yields a consistent DFA of proportional size. An iterated product construction then amplifies the gap so that an $\mathrm{opt}^k$-approximation for any fixed $k$ would solve an $\mathrm{NP}$-hard problem.

Key unstated prerequisites needed before this node is ready for formalization:

- Consistent samples and minimum consistent DFAs.
- Gap-amplifying reductions from graph coloring to automata identification.

## Depends on

- [Minimally adequate teacher and observation tables](minimally-adequate-teacher-and-observation-tables.md)

## Proof depends on

- [Minimally adequate teacher and observation tables](minimally-adequate-teacher-and-observation-tables.md)
- [Efficient PAC learning of representation classes](../computational-complexity-of-learning/efficient-pac-learning-of-representation-classes.md)

## Sources

- L. Pitt and M. K. Warmuth, "The minimum consistent DFA problem cannot be approximated within any polynomial", Journal of the ACM 40(1) (1993), 95–142, [doi:10.1145/138027.138042](https://doi.org/10.1145/138027.138042) (main theorem for DFAs over the binary alphabet).
