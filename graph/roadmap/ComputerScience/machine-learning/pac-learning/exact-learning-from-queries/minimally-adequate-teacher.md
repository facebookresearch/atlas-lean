# Minimally adequate teacher for a regular language

Fix a known finite alphabet $\Sigma$. The target is an unknown regular language
$U\subseteq\Sigma^*$, where $\Sigma^*$ denotes the finite words over $\Sigma$.
A teacher for $U$ is *minimally adequate* if it answers both kinds of query as follows:

- For a **membership query** on a word $w\in\Sigma^*$, the answer is yes if $w\in U$ and no otherwise.
- For an **equivalence query** describing a regular language $V$ over $\Sigma$, the answer is
  yes if $V=U$. Otherwise the teacher returns any word belonging to exactly one of $U$ and $V$.
  Such a word is a *counterexample*.

In the automaton presentation of an equivalence query, the description is a deterministic
finite automaton $M$ over $\Sigma$, and $V$ is its accepted language $L(M)$.

## Depends on

- [Deterministic automata on words](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md)
- [Language of a deterministic automaton](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa-accepts.md)
- [Regular languages](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Sources

- D. Angluin, *Learning regular sets from queries and counterexamples*, Information and Computation 75(2) (1987), 87–106, §§1.1–1.2, pp. 88–89, and the opening of §2, pp. 89–90. <https://doi.org/10.1016/0890-5401(87)90052-6>
