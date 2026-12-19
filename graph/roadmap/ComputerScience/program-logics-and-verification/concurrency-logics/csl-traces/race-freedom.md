# Race freedom and partial correctness from local validity

Let $\Gamma\vdash\{P\}c\{Q\}$ be well formed and locally valid in
Brookes's action-trace semantics. Thus each resource invariant is precise.
Suppose every free resource name of $c$ has an entry in $\Gamma$. Take a
global initial state $(s,h)$ with all resources available, whose store
supplies the free identifiers of the command, the assertions and the
invariants, and the identifiers on the protection lists. Suppose

$$
s,h\models P\ast I(\Gamma),
$$

where $I(\Gamma)$ separates the invariants of all the resources, or is
$\mathrm{emp}$ for the empty context.

Then $c$ is race-free from $(s,h)$: no trace of $c$ can abort globally,
including by access to an unallocated cell or by a conflict between parallel
actions. This includes abort on a finite prefix of an infinite trace.
For every trace of $c$ that runs globally from $(s,h)$ to a final state
$(s',h')$,

$$
s',h'\models Q\ast I(\Gamma).
$$

There is no conclusion of termination or freedom from deadlock.

## Depends on

- [Action traces of parallel heap commands](command-traces.md)
- [Resource contexts and local validity](local-validity.md)
- [Precise predicates](../../hoare-style-program-logics-and-verification-conditions/separation-logic-metatheory/abstract-separation-logic/precise-predicates.md)
- [Separating conjunction](../../hoare-style-program-logics-and-verification-conditions/separation-logic/star.md)
- [Empty-heap assertion](../../hoare-style-program-logics-and-verification-conditions/separation-logic/emp.md)

## Proof depends on

- [Connection between global and local traces](trace-connection.md)
- Agreement of assertion satisfaction on stores agreeing on free identifiers
  (Brookes, Lemma 9).

## Sources

- S. Brookes, [*A semantics for concurrent separation logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/brookes/www/papers/seplogicrevisedfinal.pdf),
  author copy from the author's CMU page, §13, Theorem 28
  and proof, pp. 63–64 (global conclusions); §6, Definition 7 (race freedom);
  §7, Definition 8 and Lemma 9, §§8.1–8.2, Proposal 12, p. 31, §11,
  Definition 24 and the remarks after it, p. 53, and §13, Lemma 26 (context,
  store domains, free resource names and local hypothesis); §9.1 (scope of
  partial correctness).
  Journal version: *Theoretical Computer Science* 375(1–3) (2007),
  pp. 227–270 (not read; unverified).
