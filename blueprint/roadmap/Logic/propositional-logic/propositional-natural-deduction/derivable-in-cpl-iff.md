# Completeness for truth tables

Let $\Gamma$ be a finite set of propositions and $A$ a
proposition. The sequent $\Gamma \vdash A$ is derivable in classical propositional logic (natural
deduction with every instance of $\neg\neg B \to B$ as an axiom, where $\neg B$ abbreviates
$B \to \bot$) iff every Boolean valuation $v$ of the atoms with $v(\bot) = \mathrm{false}$ that
makes every member of $\Gamma$ true also makes $A$ true.

## Remarks

The classical axiom theory is fixed, while the finite assumption set $\Gamma$ and conclusion $A$ vary. The truth of the axioms need not be repeated as a hypothesis: they hold under every valuation with falsum false. Taking $\Gamma$ empty gives the validity case, not the full content of the sequent theorem.

See [Truth of the classical axioms](eval-bool-of-mem-cpl.md).

## Sources

- [`Cslib.Logic.LegacyPL.derivableIn_cpl_iff`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L286-L291), the exact formal statement and proof.
- D. van Dalen, *Logic and Structure*, 4th ed., corrected second printing (2008), §1.5, Theorem 1.5.13 (classical derivability versus consequence). The formal theorem uses the specified double-negation axiom scheme and finite context.
