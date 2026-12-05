# Executions of verification commands

Consider a loop-free language over integer-valued variables. Expressions are total, side-effect-free first-order integer terms; tests are first-order formulas interpreted as total predicates on the current store. A command can succeed in a new store, fail an assertion, or discard its path as infeasible. These last two outcomes are distinct, and neither continues execution.

- Assignment `x := e` succeeds after updating only `x` to the value of `e` in the old store.
- Nondeterministic assignment `havoc x` can succeed in any store obtained by updating only `x` to an arbitrary integer.
- `assert B` succeeds without changing the store when $B$ is true, and fails otherwise.
- `assume B` succeeds without changing the store when $B$ is true, and discards the path otherwise.
- A sequence runs its second command only after the first succeeds, using the resulting store. A nondeterministic choice may run either branch from the original store.

A command is safe from a given store if **none** of its executions fails. Safety does not require a successful execution: `assume false` is safe from every store, but `assert false` is safe from none. A postcondition constrains only successful final stores, in addition to this separate requirement of safety.

## Depends on

No separate prerequisites: the store, command forms and outcomes are specified above.

## Proof depends on

Definition only.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §2.1, “Guarded Commands”: syntax, execution failure, infeasibility and correctness. Here the variable sort is specialized to integers.
- Gaurav Parthasarathy, Peter Müller and Alexander J. Summers, [*Formally Validating a Practical Verification Condition Generator*](https://gauravpartha.ch/papers/boogie_certificates_cav21.pdf), CAV 2021, §§3.1–3.3: nondeterministic assignment, failure versus magic, and the postcondition on normal final states.
