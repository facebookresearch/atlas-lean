# From derivability to local validity

This node covers soundness of the proof rules for the trace semantics:
under which side conditions every derivable well-formed triple
$\Gamma\vdash\{P\}c\{Q\}$, including one derived with the conjunction
rule, is locally valid. Every resource invariant here is precise, and an
invariant may mention identifiers outside its protection list.

## Depends on

- [Action traces of parallel heap commands](command-traces.md)
- [Resource contexts and local validity](local-validity.md)
- [Derivations in concurrent separation logic](derivations.md)
- [Precise predicates](../../hoare-style-program-logics-and-verification-conditions/separation-logic-metatheory/abstract-separation-logic/precise-predicates.md)

## Proof depends on

- The frame, parallel decomposition, local resource and local variable
  properties of local computations (Brookes, Theorems 19 and 21–23).

## Expansion

- Specify a sound rule set, checking freshness for existential quantification
  against the invariant variables and the protection lists as well as the command.
- State the rule-by-rule validity results, including the conditions under
  which a parallel computation decomposes into local computations, and the
  resulting induction on derivations.
- Separate Reynolds's counterexample with invariant $\mathrm{true}$ and a
  one-cell precondition from the soundness result with precise invariants.
- For the operational alternative, identify exactly which rules require
  precision in the setting of [Step-indexed safety for concurrent separation logic](../concurrent-ptr/README.md).

## Related topics

For comparison, concurrent PTR uses atomic blocks with one shared invariant in
place of named critical regions:

- [Step-indexed safety and weak triples](../concurrent-ptr/safety.md)
- [Frame rule for weak concurrent triples](../concurrent-ptr/frame-rule.md)
- [Parallel composition and race freedom for weak triples](../concurrent-ptr/parallel-safety.md)

## Sources

- S. Brookes, [*A semantics for concurrent separation logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/brookes/www/papers/seplogicrevisedfinal.pdf),
  author copy from the author's CMU page, §§8.1 and 8.3
  (contexts and rules), §10.2, pp. 51–52 (local properties), §12,
  Theorem 25, pp. 55–62, especially p. 61 (soundness target and existential case).
  Journal version: *Theoretical Computer Science* 375(1–3) (2007),
  pp. 227–270 (not read; unverified).
- P. W. O'Hearn, *Resources, concurrency, and local reasoning*,
  *Theoretical Computer Science* 375 (2007), pp. 271–307, §§2.4 and 5
  (rules) and §11 (Reynolds's example, precision and soundness) (not read; unverified).
- X. Leroy, [*Program logics*, fourth lecture, *Shared-memory concurrency: concurrent separation logic*](https://xavierleroy.org/CdF/2020-2021/4.pdf),
  Collège de France, 25 March 2021, slides 21–22 and 25–28 (critical regions
  and the simplified atomic calculus), 32–34 (atomic-block version of
  Reynolds's example) and 48 (precision in the operational proof).
- V. Vafeiadis, [*Concurrent separation logic and operational semantics*](https://people.mpi-sws.org/~viktor/papers/mfps2011-cslsound.pdf),
  MFPS 2011, author copy from the author's MPI-SWS page, §2, Figure 2,
  and §4, pp. 10–11 (precision for conjunction in the atomic-block calculus).
  Journal version: *Electronic Notes in Theoretical Computer Science* 276
  (2011) (not read; unverified).
