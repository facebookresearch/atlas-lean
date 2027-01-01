# Step-indexed safety for concurrent separation logic

A command runs on a heap split into private memory, shared memory and a frame.
The frame can include another thread's private heap. The race test looks at the
locations each thread can access next, not at all the locations in its code.

- [Reductions and errors of concurrent PTR](commands.md)
- [Step-indexed safety and weak triples](safety.md)
- [Framing a single step of a safe command](framed-step.md)
- [Frame rule for weak concurrent triples](frame-rule.md)
- [Disjoint heaps exclude an immediate race](disjoint-accesses.md)
- [Parallel composition and race freedom for weak triples](parallel-safety.md)

## Related topics

- [Frame rule](../../hoare-style-program-logics-and-verification-conditions/separation-logic/frame.md) for sequential commands with a store.

## Sources

- X. Leroy, [*Program logics*, lecture 4, *Shared-memory concurrency: concurrent separation logic*](https://xavierleroy.org/CdF/2020-2021/4.pdf),
  Collège de France, 25 March 2021, slides 16–17, 48–54 (immediate accesses, heap decomposition and rules).
- V. Vafeiadis, [*Concurrent separation logic and operational semantics*](https://people.mpi-sws.org/~viktor/papers/mfps2011-cslsound.pdf),
  MFPS 2011, author copy, §§3–4 (the operational approach with a stack).
  Journal edition: *Electronic Notes in Theoretical Computer Science* 276 (2011) (not read; unverified).
- For the trace approach mentioned on Leroy's slide 48: S. Brookes, *A semantics for concurrent separation logic*,
  *Theoretical Computer Science* 375(1–3) (2007), pp. 227–270 (not read; unverified).
