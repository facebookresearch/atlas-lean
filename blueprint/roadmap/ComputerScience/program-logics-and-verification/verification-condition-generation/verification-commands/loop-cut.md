# Checking a loop by forgetting its targets

Let $S$ be a loop-free verification command, $B$ a total test, $I$ a proposed invariant and $Q$ a postcondition. The loop `while B do S` repeats the body while the guard holds, propagating a failed assertion or a discarded path immediately. Let $X$ be the set of variables assigned by the body, including by `havoc`. For `havoc X`, assign an arbitrary integer to each of those variables in turn. Form the loop-free command $E$:

```
assert I;
havoc X;
assume I;
((assume B; S; assert I; assume false) [] (assume not B))
```

If the initial store satisfies $W(E,Q)$, the loop cannot reach an assertion failure from that store, and any successful terminating execution ends in a store satisfying $Q$. Neither termination nor the existence of a successful execution is required.

The first assertion checks entry. Forgetting the loop targets prevents the preservation check from depending on their entry values; untouched variables keep theirs. The first branch checks an arbitrary iteration from $I$ and cuts the path **after** the preservation assertion. Only the exit branch must establish $Q$. This is the [while invariant argument](../../hoare-logic/while-loop.md) with an additional obligation to exclude failed assertions in the body.

## Depends on

- [Executions of verification commands](executions.md)
- [Weakest preconditions of verification commands](weakest-preconditions.md)

## Proof depends on

- [Valid verification conditions guarantee safe execution](validity.md): apply soundness to the preservation and exit branches. Induction on completed iterations keeps the invariant at every reachable loop head. Any assertion failure would occur after finitely many such iterations, and a successful exit takes the branch where the guard is false.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §2.2, “Loops”: invariant checking, havoc of loop targets, separate preservation and exit branches, and partial correctness.
- Gaurav Parthasarathy, Peter Müller and Alexander J. Summers, [*Formally Validating a Practical Verification Condition Generator*](https://gauravpartha.ch/papers/boogie_certificates_cav21.pdf), §§3.3 and 4: partial correctness excludes finite failing traces, and the loop cut preserves this guarantee.
