# Soundness and completeness for classical theories, with ⊥ false

Let $T$ be a classical
theory, that is, one that derives $\neg\neg B \to B$ for every proposition $B$, where $\neg B$
abbreviates $B \to \bot$. For every finite set $\Gamma$ of propositions and every proposition $A$,
the sequent $\Gamma \vdash A$ is derivable from $T$ iff every Boolean valuation $v$ of the atoms
with $v(\bot) = \mathrm{false}$ that makes every member of $T$ and every member of $\Gamma$ true
also makes $A$ true.

## Remarks

The background theory $T$ may be infinite. The assumption set $\Gamma$ is finite. A valuation must satisfy both under the same assignment and give falsum the value false.

See [Boolean soundness](bool-sound-2.md), [The converse implication](derivable-in-of-forall-eval-bool.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L263-L267).

## Sources

- D. van Dalen, [*Logic and Structure*](https://web-wp.archive.org/web/20250814075039/https://www.cin.ufpe.br/~mlogica/livros/Logic%20and%20Structure%20-%20Van%20Dalen.pdf), fourth edition, corrected second printing (2008), §1.5, Theorem 1.5.13, p. 46 (classical derivability and consequence).
