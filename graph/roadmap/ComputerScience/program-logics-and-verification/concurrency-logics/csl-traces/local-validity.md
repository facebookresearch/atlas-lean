# Resource contexts and local validity

Use the integer stores and heaps of the action traces. Write $s,h\models P$
for satisfaction of a heap assertion when $s$ supplies the free identifiers
of $P$. A Boolean test uses the store alone. Use classical connectives,
existential quantification by updating the bound identifier to an arbitrary
integer witness, the empty-heap assertion $\mathrm{emp}$, points-to on the
values of two expressions (here over integers), and separating conjunction
$\ast$ with the same store on both sides. Inductively defined assertions
are also allowed. No assertion holds at $\mathrm{abort}$.

A context $\Gamma$ consists of finitely many entries $r(X_r):R_r$. Each
resource name $r$ protects a finite set of identifiers $X_r$ and has an
invariant $R_r$ that is precise at each fixed store: among the subheaps
of any given heap, at most one satisfies $R_r$ there. In a well-formed
context the names are distinct, protection sets
are pairwise disjoint, and $R_r$ has no free identifier protected by a
different resource. It may mention unprotected identifiers. Write

- $O(\Gamma)$ for the union of the protection sets,
- $F(\Gamma)$ for the union of the sets of free identifiers of the invariants,
- $I(\Gamma)$ for their separating conjunction, with empty product $\mathrm{emp}$.

Write $F$ also for free identifiers of assertions, expressions or commands,
including free assignment targets. A triple $\Gamma\vdash\{P\}c\{Q\}$ is
well formed if $\Gamma$ is well formed and $F(P)\cup F(Q)$ is disjoint from
$O(\Gamma)$.

In a local state $(s,h,A)$ the protected identifiers in the store are
exactly those protected by members of $A$. Use the global action rules on
this state with the following changes, writing $\Gamma\setminus A$ for
the context with the entries for $A$ removed:

- A store write to an identifier in $F(\Gamma\setminus A)$ aborts.
- Acquisition of an unheld $r$ adds $r$ to $A$, extends the store by
  values on exactly $X_r$ and adjoins a disjoint heap satisfying $R_r$
  in the extended store. Any such choice is possible.
- Release of a held $r$ removes $r$ from $A$, drops $X_r$ from the store
  and gives up a subheap satisfying $R_r$ in the store before release.
  The release rule gives abort if no subheap satisfies $R_r$.

Local traces compose these transitions, again counting aborts on finite
prefixes of infinite traces. For pairs $(s,h)$ the held set is empty, also
at a proper pair outcome.

The triple is *locally valid* when the following holds for every trace in
$T(c)$ and every consistent local pair $(s,h)$ with $s,h\models P$ and

$$
\operatorname{dom}(s)\supseteq (F(c)\cup F(\Gamma))\setminus O(\Gamma).
$$

Every local outcome of that trace from $(s,h)$ satisfies $Q$, so in
particular none is abort.

## Depends on

- [Action traces of parallel heap commands](command-traces.md)
- [Heap assertion](../../hoare-style-program-logics-and-verification-conditions/separation-logic/hassertion.md)
- [Empty-heap assertion](../../hoare-style-program-logics-and-verification-conditions/separation-logic/emp.md)
- [Points-to assertion](../../hoare-style-program-logics-and-verification-conditions/separation-logic/points-to.md)
- [Separating conjunction](../../hoare-style-program-logics-and-verification-conditions/separation-logic/star.md)
- [Conjunction of heap assertions](../../hoare-style-program-logics-and-verification-conditions/separation-logic/hand.md)
- [Precise predicates](../../hoare-style-program-logics-and-verification-conditions/separation-logic-metatheory/abstract-separation-logic/precise-predicates.md)

## Proof depends on

None.

## Sources

- S. Brookes, [*A semantics for concurrent separation logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/brookes/www/papers/seplogicrevisedfinal.pdf),
  author copy from the author's CMU page, §3, Definitions 1–3
  (free occurrences), §7, Definitions 8 and 11 (assertions and precision),
  §8.1 (contexts and well-formedness), §10.1, Figure 2 and §10.2,
  Definition 16 (local transitions), §11, Definition 24 (validity).
  Journal version: *Theoretical Computer Science* 375(1–3) (2007),
  pp. 227–270 (not read; unverified).
