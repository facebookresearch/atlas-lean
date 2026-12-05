# Valid verification conditions guarantee safe execution

Let $C$ be a loop-free verification command with total expressions and tests. Let $P$ and $Q$ be first-order assertions over integer stores. Suppose

$$
\models P\Rightarrow W(C,Q),
$$

where validity means truth in every store in the chosen integer interpretation. Then from **every** store satisfying $P$, no execution of $C$ fails an assertion and every successful execution finishes in a store satisfying $Q$. Discarded paths do not have to establish $Q$. The claim does not require any path to succeed.

Check `assume P; C; assert Q` against `true`. Failure can occur either inside $C$ or at the final assertion. Working backward through the initial assumption and final assertion gives a condition equivalent to the one displayed. A state-only [weakest liberal precondition for IMP](../../hoare-logic/wlp.md) also constrains terminating states, but has no distinguished assertion-failure outcome.

## Depends on

- [Executions of verification commands](executions.md)
- [Weakest preconditions of verification commands](weakest-preconditions.md)

## Proof depends on

- [Weakest preconditions of verification commands](weakest-preconditions.md): use the equation for each command constructor. For assignment, the substitution property says that $Q[e/x]$ holds in the initial store precisely when $Q$ holds after updating $x$ to the old value of $e$. At a choice both branches must be safe, and `havoc` requires all assigned values.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §§2.1–2.2: correctness as absence of failure, validity of the verification condition, substitution, and the assumption/body/assertion encoding of a specification.
