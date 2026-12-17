# The non-atomic phaser control-reachability model

A non-atomic phaser program has finitely many shared Boolean variables and finitely many task definitions, including a designated parameterless main task. Each task definition has a finite body and a list of distinct local phaser variables as parameters. Bodies use phaser creation, spawning, signaling, waiting, dropping a registration, exiting, Boolean assignment and assertion, conditionals, loops, and sequencing. Boolean expressions use shared variables, Boolean constants, negation, conjunction, disjunction, and a nondeterministic choice of either truth value. A plain next command abbreviates a signal followed by a wait; there is no atomic barrier block.

A concrete configuration has finite sets of live task identifiers and allocated phaser identifiers, a valuation of the shared Booleans, and, for each live task, its remaining instruction sequence and a partial binding of its local phaser variables to phaser identifiers. No two local variables of one task refer to the same phaser. Independently of the bindings, each task–phaser pair is either unregistered or registered with a pair $(w,s)$ of nonnegative integers, in wait-then-signal order. Initially only the main instance is live, at the start of its body, no phaser exists, and every shared Boolean is false.

An ordinary step executes the next instruction of one live task. Creation binds the named local variable to a fresh phaser and registers the creator with phases $(0,0)$; no other task is registered to the new phaser. A spawn supplies an ordered list of distinct local variables, one per formal parameter, all bound to phasers on which the spawner is registered. The fresh instance starts at the beginning of its body with those phasers bound to the corresponding parameters and with copies of the spawner's phase pairs on them; it has no other registrations. Signal, wait, and drop require the issuing task to be registered to the phaser named by the instruction. Signal increments its signal phase. Wait increments its wait phase only if that phase is strictly smaller than every registered task's signal phase on that phaser, including the issuer's. Drop removes the registration but leaves the variable binding. Exit removes the task and all its registrations. Assignment evaluates the expression and writes its Boolean result in one step. An assertion advances only if its condition is true. A conditional evaluates its guard and enters or skips its body; a loop evaluates its guard and either runs its body before testing again or continues past the loop. Each such test is a separate step, not a step that executes the selected body.

A control partial configuration names finite sets of task and phaser identifiers. It may prescribe values for any subset of shared Booleans and remaining instruction sequences for any subset of its named tasks. For each named task–phaser pair it may leave the relation unconstrained or specify registration status and either a particular referring variable, the absence of a referring variable, or no constraint on the reference. It never specifies numerical phases. A concrete configuration includes this target if its prescribed Booleans agree and there are injections of the target task identifiers and target phaser identifiers into the corresponding concrete sets that preserve every prescribed instruction sequence, registration status, and reference condition. Control reachability asks whether a finite execution from the initial configuration ends at a configuration including the target.

## Depends on

None.

## Proof depends on

None.

## Sources

- Zeinab Ganjei, Ahmed Rezine, Ludovic Henrio, Petru Eles and Zebo Peng, "On Reachability in Parameterized Phaser Programs", TACAS 2019, Part I, doi:10.1007/978-3-030-17462-0_17; arXiv:1811.07142v3, Section 3, pp. 5–8 (syntax, configurations, inclusion and Figure 2), and p. 10 (Definition 2).
