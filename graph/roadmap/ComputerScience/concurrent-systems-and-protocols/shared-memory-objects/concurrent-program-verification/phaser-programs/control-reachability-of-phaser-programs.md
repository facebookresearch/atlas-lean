# Control reachability of phaser programs is undecidable

Phasers are barriers to which dynamically spawned tasks register and on which they signal and wait. For programs that may spawn unboundedly many tasks and create unboundedly many phasers, it is undecidable whether a configuration with given control locations and Boolean values is reachable.

**Phaser programs.** A phaser program has finitely many shared Boolean variables and finitely many task definitions $T(v_1, \dots, v_k)\{s\}$ with phaser-variable parameters, including a task $\mathtt{main}$. Statements are: $v = \mathtt{newPhaser}()$ (create a phaser and register the current task to it with wait and signal values $0$), $\mathtt{asynch}(T, v_1, \dots, v_k)$ (spawn an instance of $T$, registered to the phasers referenced by the distinct variables $v_1, \dots, v_k$ with the spawner's current values), $\mathtt{drop}(v)$ (deregister), $\mathtt{signal}(v)$ (increment the task's signal value on the phaser), $\mathtt{wait}(v)$ (block until the task's wait value on the phaser is strictly smaller than the signal value of every task registered to it, then increment that wait value), $\mathtt{next}(v)$ (signal then wait), the atomic barrier block $\mathtt{next}(v)\{s\}$, Boolean assignments and assertions over conditions built from Boolean variables, $\mathtt{true}$, $\mathtt{false}$ and nondeterministic choice $\mathtt{ndet}()$ with $\vee$, $\wedge$ and $\neg$, $\mathtt{while}$ loops, sequencing and $\mathtt{exit}$. Execution starts with one instance of $\mathtt{main}$, no phaser and all shared Boolean variables $\mathtt{false}$; task instances interleave. A program is *non-atomic* if it does not use $\mathtt{next}(v)\{s\}$. A *control partial configuration* fixes the values of some Boolean variables and the control sequences of some task instances and their registrations, without constraining the wait and signal values.

**Theorem (Ganjei, Rezine, Henrio, Eles and Peng).** The following problem is undecidable: given a phaser program and a control partial configuration, is some configuration that includes it (up to renaming of task instances and phasers) reachable from the initial configuration?

The program is part of the input; executions may create arbitrarily many task instances and phasers. The paper states further limits: control reachability stays undecidable when only executions whose configurations have at most $K$ phasers referenced by task variables are considered ($K$-control-reachability; the proof uses $K = 4$), and for programs generating finitely many phasers when atomic blocks $\mathtt{next}(v)\{s\}$ are allowed; plain reachability, which also constrains wait and signal values, is undecidable for non-atomic programs generating finitely many phasers when the gaps between those values are not bounded. The first two come with proof sketches by reductions from two-counter (Minsky) machines (Theorems 8 and 9); the third is only stated, with its proof attributed to earlier work of the authors (Theorem 10).

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Two-register Minsky programs and finite-run reachability](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [The non-atomic phaser control-reachability model](non-atomic-phaser-control-model.md)
- [Counter representation by a chain of phasers and tasks](phaser-counter-chain.md)
- [Boolean-only control targets for phaser programs](phaser-boolean-only-target.md)

## Expansion

The general statement uses the full operational model of Section 3 and Figure 2, including the atomic barrier block. Non-atomic programs form a subclass with the same control targets and unchanged execution rules for their instructions, so undecidability for this subclass implies undecidability for the general problem.

The proposed reduction starts with two zero counters represented by separate chains attached to the main task. It uses shared Boolean flags for the machine state and for communication with the two unit task types. All flags, including both increment flags, both decrement flags, and the shared scratch flag, start false under the program semantics. Figure 4 also clears the scratch flag at the start of each controller loop iteration, before choosing a branch. A simulation must establish the initial machine-state valuation and the two empty chains, specify the configurations that mark the boundaries of machine steps, and justify that each completed branch preserves the representation and updates the machine-state flags correctly.

The controller and unit routines in Figure 4 do not supply that invariant. For example, at the start of a decrement branch with a two-unit chain, both units at their loop heads, and all phases zero, the leaf can signal and wait on its private child phaser, see the decrement flag, set the scratch flag, and exit. The other unit can then finish its child wait and also exit before the controller clears the decrement flag. Thus one branch can remove both units from this chain-shaped starting configuration. An increment protocol must also rule out spawning by an intermediate or newly spawned unit while the request is still set, and the handshake must prevent a later request from changing the scratch flag before earlier participants have released it. A source-backed protocol and proof are still needed to show that increments extend a chain by exactly one unit, decrements succeed only for a nonempty chain and remove exactly one unit, and a root signal followed by a wait implements the zero test exactly at the prescribed step boundaries.

The Boolean-only control target expresses the designated final-state valuation without constraining the counters. The reduction still needs both directions of the reachability correspondence: every legal finite Minsky run to the designated state must have a matching phaser execution, and any phaser execution reaching the Boolean target must yield a legal machine run to that state.

## Sources

- Zeinab Ganjei, Ahmed Rezine, Ludovic Henrio, Petru Eles and Zebo Peng, "On Reachability in Parameterized Phaser Programs", Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2019), Part I, Lecture Notes in Computer Science 11427, pp. 299–315, Springer, 2019, <https://doi.org/10.1007/978-3-030-17462-0_17>; the language and its semantics in Section 3, Theorem 2 (control reachability is undecidable in general) in Section 3, and Definition 5 with Theorems 8, 9 and 10 of Section 6, "Limitations of deciding reachability" of arXiv:1811.07142v3 (the copy read), <https://arxiv.org/abs/1811.07142v3>.
