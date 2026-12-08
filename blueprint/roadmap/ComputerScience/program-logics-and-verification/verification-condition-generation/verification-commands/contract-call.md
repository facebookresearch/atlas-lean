# Checking a procedure call against its contract

Consider a procedure with one integer value parameter $x$ and one integer result $r$, no global variables or heap, and a body that does not assign to $x$. Its contract requires $P(x)$ and ensures $Q(x,r)$. For a call `y := p(e)` with a total, side-effect-free argument $e$, choose a fresh temporary $z$ absent from the program, contract and caller's assertions. The modular verification encoding of the call is

```
z := e;
assert P(z);
havoc y;
assume Q(z, y)
```

This describes what a caller may conclude from the contract, not the callee's exact input/output relation. The caller must establish the precondition before forgetting the old result variable and must handle every new result allowed by the postcondition. Saving $e$ first matters even for `y := p(y)`: after `havoc y`, the argument and result need not coincide.

The separate body check is `assume P(x); body; assert Q(x,r)` in the verification language. Since the parameter is unchanged, it denotes the same input at both assertions. The check does not require the procedure to return and does not model writes to shared memory.

## Depends on

- [Executions of verification commands](executions.md)

## Proof depends on

Definition only.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §2.2, “Procedures”: body and call encodings for one parameter and one result without global state, including the fresh temporary when the actual argument mentions the result variable.
