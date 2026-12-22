# Non-termination of asynchronous programs with cancel is undecidable

There is no algorithm that decides whether an asynchronous program with cancel has an infinite run. The same holds for the existence of a fair infinite run and for fair starvation of a handler.

**Theorem.** It is undecidable, given an [asynchronous program with cancel](asynchronous-programs-with-cancel.md) $\mathcal{P}$, whether $\mathcal{P}$ has an infinite run from its initial configuration.

## Depends on


- [Asynchronous programs with cancel](asynchronous-programs-with-cancel.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Non-termination](has-infinite-run.md)
- [Initial configuration](init.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Clocked resetting machine](clocked-reset-machine.md)
- [Clocked resetting converts reachability to bounded infinite computation](clocked-reset-bounded-computation.md)
- [Weak counter-machine simulation by a program with cancel](cancel-weak-simulation-program.md)
- [Dispatch correspondence for the weak simulation with cancel](cancel-weak-simulation-step.md)

## Expansion

The ordinary reduction adapts the broadcast-protocol argument of Esparza, Finkel and Mayr. Clocked resetting makes reachability of $F$ equivalent to the existence of a bounded infinite computation. The remaining initial-state recurrence step is that even a bounded infinite execution starting at an arbitrary configuration of $C'$ must return to $(\ell_1,0,0,0)$ infinitely often: clearing routines terminate, and continued simulation without another clearing makes the third counter grow without bound.

The remaining infinite-run equivalence uses the [dispatch correspondence](cancel-weak-simulation-step.md) and this recurrence. If a computation of $C'$ is bounded by $k$, posting $b=k+1$ instances of $I$ leaves an $I$ available whenever a faithful step needs one. Conversely, an infinite program run cannot visit $\bot$, where the finite buffer would drain. After $\mathrm{main}$, the buffer has size at most $b$ and strictly decreases at each false zero guess, so only finitely many such guesses occur. The faithful suffix is a bounded infinite machine execution; recurrence provides a suffix beginning at the initial machine configuration. The reachability equivalence then gives that the program has an infinite run exactly when $C$ reaches $F$.

The fair non-termination argument starts each cycle by incrementing and then decrementing each of the three counters, so that a faithful repeating simulation dispatches every simulation handler infinitely often. For fair starvation, taking $b\ge k+2$ for a sum bound $k$ on the modified machine computation leaves at least two instances of $I$ pending before each dispatch of $I$, so one can remain pending indefinitely. For both variants, the reverse implication uses the ordinary soundness argument: a witnessing run is infinite, finitely many false zero guesses leave a faithful bounded suffix, and recurrence recovers a computation from the initial machine configuration and hence reachability of $F$.

## Sources

- Pierre Ganty and Rupak Majumdar, "Algorithmic verification of asynchronous programs", *ACM Transactions on Programming Languages and Systems* 34(1), Article 6, 48 pages, 2012, <https://doi.org/10.1145/2160910.2160915>; read as arXiv:1011.0551v3, <https://arxiv.org/abs/1011.0551v3>: the theorem on infinite runs in Section 7.5 and its proof, and the subsequent theorem on fair infinite runs and fair starvation.
