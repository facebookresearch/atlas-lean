# Strong completeness of classical propositional natural deduction

Let $T$ be a classical
theory, that is, one that derives $\neg\neg B \to B$ for every proposition $B$, where $\neg B$
abbreviates $B \to \bot$. Let $\Gamma$ be a finite set of propositions and $A$ a proposition. If
every Boolean valuation $v$ of the atoms with $v(\bot) = \mathrm{false}$ that makes every member of
$T$ and every member of $\Gamma$ true also makes $A$ true, then the sequent $\Gamma \vdash A$ is
derivable from $T$.

## Remarks

This is only the direction from semantic consequence to syntactic derivability. If the sequent is not derivable, adjoining $\neg A$ to the finite context is consistent relative to $T$ by classical reasoning. A Boolean model of that set and of $T$, with falsum false, is a counterexample to the semantic premise. $T$ itself is not assumed finite.

See [Relative model existence](bool-satisfiable-2.md).

## Sources

- [`Cslib.Logic.LegacyPL.Theory.derivableIn_of_forall_evalBool`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L242-L255), the exact formal statement and proof.
- D. van Dalen, *Logic and Structure*, 4th ed., corrected second printing (2008), §1.5, Lemma 1.5.11, Corollary 1.5.12 and Theorem 1.5.13 (the countermodel argument and completeness). The formal theorem is relative to a classical axiom theory.
