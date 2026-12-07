# Strong completeness of classical propositional natural deduction

Let $T$ be a classical
theory, that is, one that derives $\neg\neg B \to B$ for every proposition $B$, where $\neg B$
abbreviates $B \to \bot$. Let $\Gamma$ be a finite set of propositions and $A$ a proposition. If
every Boolean valuation $v$ of the atoms with $v(\bot) = \mathrm{false}$ that makes every member of
$T$ and every member of $\Gamma$ true also makes $A$ true, then the sequent $\Gamma \vdash A$ is
derivable from $T$.

## Remarks

This is the direction from semantic consequence to derivability. The finite context $\Gamma$ and the possibly infinite axiom theory $T$ have different roles; every valuation considered in the premise must satisfy both.

See [Relative model existence](bool-satisfiable-2.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L242-L255).

## Sources

- D. van Dalen, [*Logic and Structure*](https://web-wp.archive.org/web/20250814075039/https://www.cin.ufpe.br/~mlogica/livros/Logic%20and%20Structure%20-%20Van%20Dalen.pdf), fourth edition, corrected second printing (2008), §1.5, Lemma 1.5.11 and Corollary 1.5.12, p. 45; Theorem 1.5.13, p. 46. The judgment above is relative to a classical axiom theory.
