# Compactness theorem for first-order logic

Fix a first-order language $L$ with logical equality and a theory $T$, a set of closed $L$-sentences. A model here has a **nonempty** carrier, interprets all the symbols of $L$, and satisfies every sentence in the theory. Then

$$
(\exists M\; M\models T)\quad\Longleftrightarrow\quad
\bigl(\forall T_0\subseteq T\text{ finite},\ \exists M_0\; M_0\models T_0\bigr).
$$

The model on the right may depend on $T_0$. “Finite” qualifies the subtheory, not the carrier. For example, in the language with equality, take one sentence for each positive $k$ saying that there are at least $k$ elements. Every finite subtheory has a finite model, but the whole theory has no finite model. The theorem makes no countability assumption on $T$ or on the signature. It is a statement about satisfiability, not about what a proof calculus derives.

In Mathlib a sentence has no free variables, so no assignment is an argument of this judgment. Satisfiability uses a bundled nonempty model in the universe of the language symbols. In the reverse implication the formal proof chooses a model for each finite subtheory and forms an ultraproduct. These choices and the ultraproduct are proof ingredients, not extra hypotheses.

## Sources

- [Mathlib: `FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Satisfiability.lean#L101-L119), with [satisfiability and finite satisfiability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Satisfiability.lean#L65-L71), [the nonempty model bundle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Bundled.lean#L72-L78), and [sentences and theories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Syntax.lean#L320-L329).
- U. Waldmann, [*Automated Reasoning I*, winter 2019/20](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), §3.12, Theorem 3.39, p. 80. From §3.7, p. 61, the notes work without equality and assume at least one constant symbol. In that setting Theorem 3.39 states the unsatisfiability form: if the theory is unsatisfiable, some finite subtheory is already unsatisfiable. The proof uses the leaves of a finite resolution refutation after clausification. The Mathlib theorem above includes equality and does not require a constant symbol.
