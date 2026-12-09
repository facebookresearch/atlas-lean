# Model existence for arbitrary languages

Let $L$ be a first-order language, with no
countability hypothesis on its symbols. Every consistent set $S$ of formulas of $L$ with free
variables in $\mathbb{N}$ is satisfiable: there are a nonempty $L$-structure $M$, in the larger of
the universes of the function symbols and the relation symbols of $L$, and an assignment
$v : \mathbb{N} \to M$ under which every formula of $S$ holds.

The proof applies the finite case to each finite subset of $S$ and then the compactness theorem.

## Sources

- [`Cslib.Logic.FOL.exists_model_of_consistent_general`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L740-L786), the exact formal statement and proof. The proof invokes [compactness for a first-order theory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Satisfiability.lean#L101) after replacing free variables by constants.
- L. Henkin, *The completeness of the first-order functional calculus*, J. Symbolic Logic 14, 1949, 159-166: the Theorem, that a consistent set of closed formulas is satisfiable in a domain with as many elements as there are primitive symbols. Henkin's language has relation symbols but no function symbols, and he gives the proof for countably many primitive symbols. For a calculus with identity he states the Theorem with a domain of at most that many elements.
- H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, 2nd ed., Springer 1994, Chapter V, introduction, p. 75: every consistent set of formulas, with free variables allowed, is satisfiable; Section 3 of that chapter treats arbitrary symbol sets.
