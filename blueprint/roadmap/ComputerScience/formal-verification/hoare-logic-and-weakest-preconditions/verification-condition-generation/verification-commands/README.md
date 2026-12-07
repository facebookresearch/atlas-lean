# Verification with assertions, assumptions and havoc

A loop-free verification program is correct when no execution fails an assertion. A false assumption instead makes its path infeasible. A verification condition must account for every value a nondeterministic assignment can choose, not just one successful choice.

## Idea

Compare `havoc x; assume x > 0; assert x > 0` with `havoc x; assert x > 0`. The first passes: a nonpositive choice never reaches the assertion. The second fails for the choice zero. Reading the same commands backward explains the difference: an assumption introduces an implication, an assertion a conjunction, and `havoc` a universal quantifier.

## Statements

- [Executions of verification commands](executions.md)
- [Weakest preconditions of verification commands](weakest-preconditions.md)
- [Valid verification conditions guarantee safe execution](validity.md)
- [Checking a loop by forgetting its targets](loop-cut.md)
- [Checking a procedure call against its contract](contract-call.md)
