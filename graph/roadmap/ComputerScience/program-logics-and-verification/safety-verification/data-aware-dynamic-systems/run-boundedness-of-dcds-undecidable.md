# Run-boundedness of data-centric dynamic systems is undecidable

A data-centric dynamic system evolves a relational database through actions that may call external services returning arbitrary new values. Whether every run of such a system uses only boundedly many distinct values, the condition under which verification becomes decidable, cannot be decided, even with deterministic services.

**Setting (Bagheri Hariri, Calvanese, De Giacomo, Deutsch and Montali).** A *data-centric dynamic system* (DCDS) $\mathcal{S} = \langle \mathcal{D}, \mathcal{P} \rangle$ has a *data layer* $\mathcal{D} = \langle C, \mathcal{R}, E, I_0 \rangle$, consisting of a countably infinite set of values $C$, a finite relational schema $\mathcal{R}$, finitely many equality constraints $E$ (implications from domain-independent first-order queries to equalities, such as keys) and an initial instance $I_0$ satisfying them; and a *process layer* $\mathcal{P} = \langle F, A, \varrho \rangle$, consisting of a finite set $F$ of service functions, a finite set $A$ of parameterized actions whose effects are rules $q^+_i \wedge Q^-_i \rightsquigarrow E_i$, pairing a union of conjunctive queries $q^+_i$ with a first-order filter $Q^-_i$ over the current instance and producing facts $E_i$ that may contain service calls $f(\dots)$, the next instance being the union of the grounded effects, and a finite set $\varrho$ of condition-action rules that say which actions may be executed with which parameters. Services are *deterministic* if a call with the same arguments returns the same value at every point of a run. The concrete transition system of $\mathcal{S}$ has as states pairs $\langle I, \mathcal{M} \rangle$ of an instance $I$ over $C$ satisfying $E$ and a service-call map $\mathcal{M}$ recording the results of the calls made so far, labelled by the instance $I$; it starts from $\langle I_0, \emptyset \rangle$, with a transition for every applicable action instance and every choice of results for new service calls, calls already in $\mathcal{M}$ returning their recorded values (determinism), provided the resulting instance satisfies $E$. A run is *bounded by* $b$ if fewer than $b$ distinct values occur in the active domains of the instances of all its states together, and $\mathcal{S}$ is *run-bounded* if some $b$ bounds every run.

**Theorem (Bagheri Hariri, Calvanese, De Giacomo, Deutsch and Montali).** Checking run-boundedness of DCDSs with deterministic services is undecidable.

The same paper shows that, for DCDSs with deterministic services, verification is undecidable in general (already for propositional LTL safety properties), while verification of properties in the first-order $\mu$-calculus fragment $\mu\mathcal{L}_A$ is decidable for run-bounded systems, and gives weak acyclicity as a sufficient syntactic condition for run-boundedness.

## Depends on

- [Relational schema](../../../databases/dependencies-and-the-chase/relational-schema.md)
- [Database instance](../../../databases/dependencies-and-the-chase/instance.md)
- [Active domain of a database instance](../../../databases/dependencies-and-the-chase/active-domain.md)
- [Relational calculus and domain independence](../../../databases/relational-calculus/relational-calculus-and-domain-independence.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Tape-boundedness of deterministic Turing machines is undecidable](tape-boundedness-is-undecidable.md)

## Expansion

The remaining step is the effective reduction from tape-boundedness to run-boundedness. Specify the encoding of a machine configuration by the relations $\mathit{right}(x,y)$ for neighboring cell identifiers, $\mathit{sym}(c,s)$ for cell contents, and $\mathit{head}(c)$ for the head position, together with the control state and the $\mathit{halted}$ flag. Give the effects of the single always-enabled action that simulates a machine step, and show how the constraints force the service to return a fresh cell identifier when the head leaves the visited segment. Prove the run correspondence up to the choice of fresh identifiers, including the treatment of halting, and show that the number of distinct values seen along a run grows with the visited segment, with a bound uniform over service-result choices whenever the machine is tape-bounded. The resulting equivalence is between tape-boundedness and run-boundedness, not directly between halting and run-boundedness as asserted in the proof of Theorem 4.6: a machine can run forever within a fixed tape segment. The linked tape-boundedness theorem supplies the halting reduction needed to complete the argument.

## Sources

- Babak Bagheri Hariri, Diego Calvanese, Giuseppe De Giacomo, Alin Deutsch and Marco Montali, "Verification of relational data-centric dynamic systems with external services", Proceedings of the 32nd ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2013), pp. 163–174, 2013, <https://doi.org/10.1145/2463664.2465221>; read in arXiv:1203.0024v1, <https://arxiv.org/abs/1203.0024v1>: the definitions of Sections 2 ("Data-Centric Dynamic Systems") and 4 ("Deterministic Services"), Theorem 4.6 (undecidability of run-boundedness), Theorem 4.1 (undecidability of verification, with the Turing machine construction in its proof), Theorem 4.2 (decidability for run-bounded systems) and Theorem 4.7 (weak acyclicity), in the numbering of that version.
