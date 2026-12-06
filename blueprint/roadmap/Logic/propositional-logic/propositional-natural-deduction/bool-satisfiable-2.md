# Model existence for propositional natural deduction

Let $T$ be an intuitionistic theory,
that is, one that derives $\bot \to B$ for every proposition $B$. If a set $S$ of propositions is
consistent relative to $T$, then $T \cup S$ is satisfiable: some Boolean valuation $v$ of the atoms
with $v(\bot) = \mathrm{false}$ makes every member of $T$ and every member of $S$ true.

## Remarks

The set $S$ may be infinite. Consistency means no finite subset of $S$ derives falsum using axioms from $T$. The hypothesis on $T$ is derivability of ex falso, not double-negation elimination. A maximal extension gives one Boolean valuation satisfying all of $S$ and all of $T$. This model-existence result is not an assertion that Boolean validity implies derivability in intuitionistic logic.

See [Relative consistency](consistent-with.md), [Truth in a maximal extension](eval-bool-eq-true-iff.md).

## Sources

- [`Cslib.Logic.LegacyPL.Theory.ConsistentWith.boolSatisfiable`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L226-L234), the exact formal statement and proof.
- D. van Dalen, *Logic and Structure*, 4th ed., corrected second printing (2008), §1.5, Lemma 1.5.11 (a valuation for a consistent set). The separate axiom set and its ex-falso assumption are part of the formal statement here.
