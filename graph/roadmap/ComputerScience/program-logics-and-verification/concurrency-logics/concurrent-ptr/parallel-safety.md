# Parallel composition and race freedom for weak triples

This node concerns the conditions under which the parallel rule for concurrent PTR is valid in
the presence of the race error. With shared invariant $J$, commands $c_1,c_2$ and heap assertions
$P_1,P_2,Q_1,Q_2$, the rule has premises

$$J\models\{P_i\}\,c_i\,\{\lambda v.\,Q_i\}\qquad (i=1,2)$$

and proposed conclusion

$$J\models\{P_1\ast P_2\}\,c_1\parallel c_2\,\{\lambda v.\,Q_1\ast Q_2\}.$$

The postconditions ignore the result $v$, and $\ast$ combines assertions by separating conjunction.
The race-freedom target is to exclude overlapping immediate non-atomic accesses throughout execution.

## Depends on

- [Reductions and errors of concurrent PTR](commands.md)
- [Step-indexed safety and weak triples](safety.md)
- [Separation algebras](../../hoare-style-program-logics-and-verification-conditions/separation-logic-metatheory/abstract-separation-logic/separation-algebras.md) (separating conjunction on heaps)

## Proof depends on

- [Framing a single step of a safe command](framed-step.md)
- [Disjoint heaps exclude an immediate race](disjoint-accesses.md)

## Expansion

The displayed weak-triple premises do not suffice for the proposed conclusion with the race rule.
They exclude errors on heaps extended by shared memory and a frame. The disjoint-access lemma
instead tests each command on its private heap alone.

- Supply the missing invariant: at every step where the race test applies, each residual command
  must have its immediate non-atomic accesses in the domain of its current private heap. Establish
  this for the initial split and preserve it for both threads after each reduction and heap split.
- State the indexed parallel composition lemma for that condition, including the race case and the index change for the idle thread.
- State the resulting parallel rule and race-freedom guarantee with the required initial heap decomposition.

## Sources

- X. Leroy, [*Program logics*, lecture 4, *Shared-memory concurrency: concurrent separation logic*](https://xavierleroy.org/CdF/2020-2021/4.pdf),
  Collège de France, 25 March 2021, slides 16–17 (disjoint accesses), 30 (parallel rule),
  49–53 (weak triples and heap splits) and 54 (race-freedom target).
- V. Vafeiadis, [*Concurrent separation logic and operational semantics*](https://people.mpi-sws.org/~viktor/papers/mfps2011-cslsound.pdf),
  MFPS 2011, author copy, §4, Lemma 4.3 and proof of Lemma 4.9 (decreasing the index of the idle
  thread in the stack-based calculus); §5, Figure 3 and Definition 5.1(iii) (access control in the
  distinct calculus of named critical regions, whose race test requires a write).
  Journal edition: *Electronic Notes in Theoretical Computer Science* 276 (2011) (not read; unverified).
