# Functional completeness of `→` and `⊥`

Every Boolean function of the atoms in a
finite list is the truth table, on valuations with `⊥` false, of a proposition built with
`→` alone.

## Remarks

“Implication alone” restricts the internal connective nodes, not the leaves: any propositional atom, including $\bot$, is permitted. For a function supported by a finite list, there is one such formula that realizes the function on every valuation with $v(\bot)=0$. Without the fixed-false leaf an implication-only language cannot realize constant false: making every atom true makes every implication-only formula true.

See [The allowed syntax](is-imp-bot.md), [Preservation of truth values](eval-bool-to-imp-bot.md).

## Sources

- [`Cslib.Logic.LegacyPL.exists_isImpBot_evalBool_eq`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/FunctionalCompleteness.lean#L173-L178), the exact formal statement and proof.
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (2001), §1.5, Theorem 15B (realization of Boolean functions of positive arity) and Theorem 15D (the two bases using negation). Those are not statements about the present syntactic predicate; the formal proof uses the implication-and-falsum translation.
