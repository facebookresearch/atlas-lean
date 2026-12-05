# Safe regression test selection and modification-traversing tests

After a program is modified, regression test selection reruns only part of the existing test suite. A selection is *safe* when it keeps every test that could expose a fault in the new version; Rothermel and Harrold characterise a superset of those tests syntactically, as the tests whose execution traces change.

**Setting.** Let $P$ be a program, $P'$ a modified version and $T$ a test suite for $P$. Assume every test in $T$ is non-obsolete (it is still a valid test of $P'$ with the same specified output) and that for each $t \in T$, $P$ terminated on $t$ and produced its specified output.

**Definition (execution traces).** The *execution trace* $ET(P(t))$ records the statements encountered by $t$ in order. Use the paper's convention for procedure-level variable and type declarations: a control-flow graph has a declaration node for them, in compiler order, and every test entering the procedure traverses its declaration node. The trace therefore records the declarations even if no executable statement was edited. Two traces are *equivalent* when they have the same length and corresponding statements have identical text apart from extra whitespace outside character constants. Whitespace that separates tokens is not extra: `int x` and `intx` are different.

**Definition (modification-traversing).** A test $t$ is *modification-traversing* for $P$ and $P'$ when $ET(P(t))$ and $ET(P'(t))$ are not equivalent: it executes new or changed code of $P'$, or code of $P$ no longer present in $P'$.

**Definition (safety).** A test $t \in T$ is *fault-revealing* when $P'$ run on $t$ fails to produce the specified output. A regression test selection technique is *safe* when, for every $P$, $P'$ and $T$, the subset $T' \subseteq T$ it selects contains every fault-revealing test.

**Controlled regression testing** is the practice of testing $P'$ under conditions equivalent to those used to test $P$, holding every factor other than the code fixed. Under it, the modification-traversing tests contain the fault-revealing ones, so selecting all modification-traversing tests is safe.

**Example.** If the only edit to a deterministic procedure changes a loop condition, a test whose execution never reaches that loop follows the same unchanged statements under controlled conditions. A test that evaluates the lexically changed condition is modification-traversing even if the condition is false and the loop body never runs. For a declaration-only edit in C, change a procedure's `typedef signed char Sample;` to `typedef unsigned char Sample;`, keeping `Sample x = -1; return x < 0;` unchanged. A call that returned 1 now returns 0. Its trace includes the changed declaration, so the test is selected; a trace of executable statements alone would miss it.

## Depends on

None.

## Proof depends on

None.

## Sources

- Gregg Rothermel and Mary Jean Harrold, "A Safe, Efficient Regression Test Selection Technique", *ACM Transactions on Software Engineering and Methodology* 6(2):173–210, April 1997, [source text](https://doi.org/10.1145/248233.248262): Section 2 (regression test selection problem, obsolete tests), pp. 175–178; Section 3, the definitions of execution trace, equivalence of traces, lexicographic equivalence and modification-traversing tests, and the assumptions that tests are non-obsolete and that P produced its specified output, pp. 178–179; Section 3.1.2, "Correctness of the Algorithm": controlled regression testing, fault-revealing tests, safety, the statement that under controlled regression testing the modification-traversing tests are a superset of the fault-revealing tests (credited to Rothermel's 1996 dissertation), and Theorem 3.1.2.1 (the algorithm SelectTests is safe for controlled regression testing), pp. 184–185; Section 3.1.4, “Handling Variable and Type Declarations”, p. 188 (declaration nodes and the tests attached to their incoming edges).
