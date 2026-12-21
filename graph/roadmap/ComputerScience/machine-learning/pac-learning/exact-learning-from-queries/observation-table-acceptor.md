# Acceptor of a closed and consistent observation table

Let $(S,E,T)$ be a closed and consistent observation table over a finite alphabet $\Sigma$.
Write $\varepsilon$ for the empty word and $\operatorname{row}(t)$ for the row indexed by
$t\in S\cup S\Sigma$. The deterministic finite automaton $M(S,E,T)$ over $\Sigma$ has:

- state set $Q=\{\operatorname{row}(s):s\in S\}$;
- initial state $q_0=\operatorname{row}(\varepsilon)$;
- accepting set $F=\{\operatorname{row}(s):s\in S,\ T(s)=1\}$;
- transition function $\delta:Q\times\Sigma\to Q$ given by
  $\delta(\operatorname{row}(s),a)=\operatorname{row}(sa)$ for $s\in S$ and $a\in\Sigma$,
  where $sa$ appends $a$ to $s$.

## Depends on

- [Deterministic automata on words](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md)
- [Observation table for a regular language](observation-table.md)
- [Row of an observation table](observation-table-row.md)
- [Closed observation table](closed-observation-table.md)
- [Consistent observation table](consistent-observation-table.md)

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Information and Computation 75(2) (1987), 87–106, §2.1, pp. 90–91. <https://doi.org/10.1016/0890-5401(87)90052-6>
