# Checking a loop by forgetting its targets

Let $S$ be a loop-free verification command, $B$ a total test, $P$ a precondition, $I$ a proposed invariant and $Q$ a postcondition. The loop `while B do S` repeats the body while the guard holds, propagating a failed assertion or a discarded path immediately. Let $X$ be the set of variables assigned by the body, including by `havoc`. For `havoc X`, assign an arbitrary integer to each of those variables in turn. Form the loop-free command $E$:

```
assert I;
havoc X;
assume I;
((assume B; S; assert I; assume false) [] (assume not B))
```

If $P\Rightarrow W(E,Q)$ is true in every integer store, then from every store satisfying $P$ the loop cannot reach an assertion failure, and any successful terminating execution ends in a store satisfying $Q$. Neither termination nor the existence of a successful execution is required.

The initial assertion checks entry. Forgetting the loop targets prevents the preservation check from depending on their entry values; untouched variables keep theirs. The first branch checks an arbitrary iteration from $I$ and cuts the path **after** the preservation assertion. Only the exit branch must establish $Q$. This is the [while invariant argument](../../hoare-logic/while-loop.md) with an additional obligation to exclude failed assertions in the body.

## Depends on

- [Executions of verification commands](executions.md)
- [Weakest preconditions of verification commands](weakest-preconditions.md)

## Proof depends on

- [Valid verification conditions guarantee safe execution](validity.md). Write $F=\exists X.\,P$ for the assertion that the current store agrees outside $X$ with some store satisfying $P$. Expanding $W(E,Q)$ gives $P\Rightarrow I$, the body obligation $F\land I\land B\Rightarrow W(S,I)$, and the exit obligation $F\land I\land\neg B\Rightarrow Q$. Soundness applied to the body obligation excludes failures and preserves $I$ on successful iterations. Since the body changes only $X$, it also preserves $F$. Induct on completed iterations: every reachable loop head satisfies $F\land I$. A failure would occur after a finite number of iterations; a successful exit satisfies $Q$ by the exit obligation.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §2.2, “Loops”: invariant checking, havoc of loop targets, separate preservation and exit branches, and partial correctness.
- Gaurav Parthasarathy, Peter Müller and Alexander J. Summers, [*Formally Validating a Practical Verification Condition Generator*](https://gauravpartha.ch/papers/boogie_certificates_cav21.pdf), §§3.3 and 4: partial correctness excludes finite failing traces; the authors certify individual applications of the loop transformation in Boogie.
