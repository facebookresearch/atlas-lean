# Exact-time reachability emptiness is undecidable for parametric timed automata

Consider parametric timed automata $\mathcal{A}$ with exactly four clocks and two parameters. Require that one clock $x$ starts at zero and is never reset, and that the designated target $q$ is not initial, has the identically true invariant, has no outgoing edges, and has guard $x=1$ on every incoming edge. Even on this class, it is undecidable whether the set of parameter valuations $v$ for which a finite run of $v(\mathcal{A})$ enters $q$ at elapsed time $1$ is empty. Elapsed time is measured from the start of the run to entry into $q$, excluding any subsequent delay.

**Proof sketch.** Take an input to the bounded-time reachability emptiness problem: a parametric timed automaton with three clocks, two parameters, a designated target $r$, and time bound $1$. Add a fresh clock $x$ that starts at zero and is never reset, and two fresh locations $w$ and $q$ with identically true invariants. Both are nonurgent, so arbitrary nonnegative delay is allowed at either location. Add an unguarded edge from $r$ to $w$ and an edge from $w$ to $q$ guarded by $x=1$, neither resetting any clock. The source puts the guarded edge directly at $r$; the intermediate location $w$ is added here so that the invariant at $r$ cannot prevent waiting until time $1$. For each valuation, a run reaching $r$ by time $1$ can enter $w$ immediately, wait there until time $1$, and enter $q$. Conversely, any run entering $q$ must have reached $r$ by time $1$.

## Depends on

- [Timed opacity of parametric timed automata](timed-opacity-of-parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Time-bounded EF-emptiness of parametric timed automata is undecidable](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/parametric-timed-automata/time-bounded-ef-emptiness-of-parametric-timed-automata-is-undecidable.md)

## Sources

- Étienne André, Didier Lime, Dylan Marinho, and Jun Sun, "Guaranteeing timed opacity using parametric timed model checking", ACM Transactions on Software Engineering and Methodology 31(4) (2022), doi:10.1145/3502851, arXiv:2206.05438v1, Section 7.1, Lemma 4, its proof, and Figure 8, p. 22.
