# One-step soundness of ordered superposition

For each permitted inference with premises $C_1,\ldots,C_n$ and conclusion $C_0$, every nonempty $\Sigma$-structure with equality interpreted as identity that satisfies the universal closure of **each** premise satisfies the universal closure of $C_0$. Thus ${\{C_1,\ldots,C_n\}}\models C_0$ is semantic consequence, not validity of $C_0$ alone. The statement is about a single inference, not completeness of a saturated set.

## Proof sketch

Fix a structure satisfying the premises and an assignment to the variables of the conclusion. Evaluate a substituted variable by evaluating its substituting term under this assignment. Induction on term structure then identifies evaluation of a substituted term with evaluation under the induced assignment. It therefore suffices to consider the instantiated premises under the one assignment. If one of the unselected disjuncts is true, the conclusion is true.

Otherwise, for either superposition rule the selected equality of the left premise is true. Its left side is unified with the selected subterm on the right. Replacing that occurrence by an equal value does not change the value of the surrounding term, by induction on the context. The positive or negative right literal retains its truth value. For equality resolution the two sides unify, so the selected disequality cannot be the true disjunct. For equality factoring the two left sides unify. If the two right sides differ, the conclusion’s disequality is true; if they agree, truth of either selected equality makes the retained equality true. Eligibility only restricts which of these instances are taken.

## Depends on

- [The four inference schemata and eligibility conditions](superposition-calculus.md)

## Proof depends on

- [Recursive evaluation of terms in a structure](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.3, Theorem 3.1, p. 52. The notes leave the proof as an exercise; the case analysis here is supplied separately.
