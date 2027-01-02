# Frame rule for weak concurrent triples

Let $c$ be a concurrent PTR command. Let $J,P,R$ be heap assertions and $Q$ a postcondition
assigning a heap assertion to each result value. The following implication holds for weak triples:

$$J\models\{P\}\,c\,\{Q\}\quad\Longrightarrow\quad
J\models\{P\ast R\}\,c\,\{\lambda v.\,Q(v)\ast R\}.$$

Here $\ast$ is separating conjunction. The shared invariant $J$ is the same on both sides.

## Depends on

- [Reductions and errors of concurrent PTR](commands.md)
- [Step-indexed safety and weak triples](safety.md)
- [Separation algebras](../../hoare-style-program-logics-and-verification-conditions/separation-logic-metatheory/abstract-separation-logic/separation-algebras.md) (separating conjunction on heaps)

## Proof depends on

- [Framing a single step of a safe command](framed-step.md)

## Sources

- X. Leroy, [*Program logics*, lecture 4, *Shared-memory concurrency: concurrent separation logic*](https://xavierleroy.org/CdF/2020-2021/4.pdf),
  Collège de France, 25 March 2021, slides 32 and 50–53 (frame rule, weak validity and heap decomposition).
- V. Vafeiadis, [*Concurrent separation logic and operational semantics*](https://people.mpi-sws.org/~viktor/papers/mfps2011-cslsound.pdf),
  MFPS 2011, author copy, §2, Figure 2, and §4, Lemma 4.10 (framing at a fixed index in the
  stack-based calculus, where the command must not assign to variables free in the frame assertion).
  Journal edition: *Electronic Notes in Theoretical Computer Science* 276 (2011) (not read; unverified).
