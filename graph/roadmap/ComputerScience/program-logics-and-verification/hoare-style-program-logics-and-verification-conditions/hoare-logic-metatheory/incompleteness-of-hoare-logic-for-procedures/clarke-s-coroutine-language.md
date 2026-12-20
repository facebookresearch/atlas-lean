# Clarke's coroutine language

Clarke's $L_{c,r}$ uses the assignments, conditionals, loops, blocks and static scope of his
[Algol-like language](algol-like-programs-with-procedure-parameters.md). It allows recursion without
parameters: a routine can declare a procedure that calls itself with no arguments. Each call has
its own local variables.

A coroutine pairs two statements $Q_1$ and $Q_2$. Control starts in $Q_1$, and only completion of
$Q_1$ terminates the coroutine. The two transfers of control are:

- An `exit` in $Q_1$ suspends it and starts $Q_2$ on the first transfer. On later transfers it
  continues $Q_2$ just after the `resume` where $Q_2$ last suspended itself.
- A `resume` in $Q_2$ suspends it and continues $Q_1$ just after its last `exit`.

If the transfer took place inside a recursive call, control returns to that particular invocation,
with its locals, not to a fresh call of the same procedure. Both routines can access variables
declared outside the coroutine. The partial-correctness and expressibility conditions are those
of the Algol-like language, applied to the resulting program semantics.

## Depends on

- [Algol-like programs with procedure parameters](algol-like-programs-with-procedure-parameters.md)

## Proof depends on

None.

## Sources

- E. M. Clarke Jr., [Programming Language Constructs for Which It Is Impossible To Obtain Good Hoare Axiom Systems](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Papers%20In%20Refereed%20Journals/79_impossible_hoareaxiom.pdf), *Journal of the ACM* 26(1):129–147, 1979, §2, pp. 131–133 (including Definitions 2.1–2.3), §7, pp. 143–144 (control transfers), and §8, pp. 144–145 (definition of $L_{c,r}$ and the routines in the proof of Lemma 8.1).
