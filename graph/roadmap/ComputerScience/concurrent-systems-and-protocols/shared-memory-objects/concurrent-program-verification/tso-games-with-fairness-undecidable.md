# Games on programs under TSO semantics are undecidable with fairness

When the execution of a concurrent program under total store order is viewed as a game between a player choosing instructions and a player choosing when buffered writes reach memory, safety games with process fairness and reachability games with update fairness are undecidable.

**Setting (Spengler).** A TSO program consists of finitely many finite-state processes over shared variables with a finite data domain; under total store order each process has an unbounded FIFO buffer of pending writes, and buffered messages are updated to the shared memory at nondeterministic times. A program induces a game: in configurations owned by the *process player* $A$ she executes an instruction of some process, and in configurations owned by the *update player* $B$ he updates any number of buffered messages (possibly none) to memory; the two alternate. A play that ends in a deadlock is won by the player who did not get stuck. A set of local states induces the target configurations, those in which some process is in such a state. In a *reachability game* $A$ wins plays reaching a target configuration; in a *safety game* she wins plays avoiding them. *Process fairness* requires that every process enabled infinitely often on $A$'s turns executes infinitely often; *update fairness* requires that whenever the program is deadlocked on $A$'s turn, all buffers are empty. The reachability (safety) problem asks whether the initial configuration is winning for $A$, where in the safety game with process fairness $A$ must also play fairly, and in the reachability game with update fairness $A$ also wins every play on which $B$ violates update fairness.

**Theorem (Spengler).**

1. The safety problem for TSO games with process fairness is undecidable.
2. The reachability problem for TSO games with update fairness is undecidable.

Without these fairness conditions, the same paper reduces both problems to games on single-process programs and states that they are PSPACE-complete, leaving the proofs of both bounds to its extended version (Section 6).

## Depends on

- [The x86-TSO abstract machine](../../weak-memory-models/the-x86-tso-abstract-machine.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [State reachability in a perfect channel system](perfect-channel-state-reachability.md)
- [Channel-control gadgets for the update-fair TSO construction](tso-channel-control-gadgets.md)
- [The normal message-rotation path in the TSO channel simulation](tso-channel-rotation-path.md)
- [The guarded first process in the process-fair TSO construction](tso-receive-rotation-guard.md)

## Expansion

Both reductions start from state reachability in a perfect channel system. The linked page defines the problem and its reliable FIFO semantics; the undecidability proof remains a separate prerequisite, cited but not given in Section 2.

The gadget pages specify how the first process enqueues channel messages, how the helper moves them through shared memory using an auxiliary flag and fences, and how the process-fair first process reads a transition identifier and guards against a rotation outside a matching receive. The remaining simulation argument must relate the initial channel and each simulated configuration to the first process’s FIFO buffer and the values temporarily in shared memory. It must account for the helper’s violation transitions and show that completed simulations preserve FIFO order, admit exactly one rotation per simulated receive, and neither discard nor duplicate a message.

The two forcing arguments are distinct. In Section 7, identify the deadlocked process turns at which update fairness forces the update player to make progress. In Section 8, integrate the one-state transition writers on the shared variable $z$, the guarded first process, and the helper into the game, then show that process fairness lets the update player select channel edges and force the process player to complete their simulation. For each construction, establish the winning-strategy correspondence, including the outcomes for protocol deviations and how the designated channel state induces the reachability or safety objective.

## Sources

- Stephan Spengler, "Reachability and Safety Games under TSO Semantics", Proceedings of the Fifteenth International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2024), EPTCS 409, pp. 154–171, 2024, <https://doi.org/10.4204/EPTCS.409.14>; Section 4 (games), Section 5 (TSO games, with Theorem 4 reducing them to single-process games), Section 6 (decidability and PSPACE-completeness without fairness), Theorem 8 of Section 7 (update fairness in reachability games) and Theorem 9 of Section 8 (process fairness in safety games) of arXiv:2411.00847v1, read at <https://arxiv.org/abs/2411.00847v1>.
