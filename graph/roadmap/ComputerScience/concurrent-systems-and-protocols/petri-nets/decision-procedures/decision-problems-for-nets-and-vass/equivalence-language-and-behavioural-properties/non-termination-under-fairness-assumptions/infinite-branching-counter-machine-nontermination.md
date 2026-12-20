# Non-termination of infinite-branching counter machines is Σ¹₁-complete

Use the error-free counter instructions and initial configuration of Demri
and Lazić. A machine has finitely many control states, one of them initial,
and finitely many natural-number counters. A configuration consists of the
current state and the counter values. A run starts in the initial state with
all counters at zero.

Each of the finitely many rules specifies a source state, a target state and
an operation on one counter. The machine nondeterministically chooses an
enabled outgoing rule, performs its operation and enters its target state.
The three base operations use reliable steps, with no counter losses: increment
by one, decrement by one only if the value is positive, or test for zero
without changing the value, enabled only at zero.

An *infinite-branching counter machine* also allows a rule that adds a
nondeterministically chosen natural number to the selected counter in a
single step. The following problem is $\Sigma^1_1$-complete: given such a
machine, does it have an infinite computation on empty input $\varepsilon$,
that is, an infinite sequence of moves from the initial configuration?

## Depends on

- [Lossy counter machines](../../../../../distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) (only the reliable steps under “Counter machines”)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246); read in [arXiv:cs/0610027v3](https://arxiv.org/abs/cs/0610027v3), §2.6, p. 11 (Minsky instructions and decrement guard) and p. 12 (zero test and initial configuration of a run).
- Rodney R. Howell, Louis E. Rosier and Hsu-Chun Yen, ["A taxonomy of fairness and temporal logic problems for Petri nets"](https://scholars.lib.ntu.edu.tw/bitstreams/52f7e6b0-eafe-4b8e-8c09-f236bd7f4457/download), *Theoretical Computer Science* 82(2):341–372, 1991, National Taiwan University copy, §4, p. 361 (arbitrary addition and Lemma 4.12 on empty input) and p. 362 (zero-test and arbitrary-add rules).
