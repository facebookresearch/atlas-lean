# Soundness and completeness for classical theories, with ⊥ false

Let $T$ be a classical
theory, that is, one that derives $\neg\neg B \to B$ for every proposition $B$, where $\neg B$
abbreviates $B \to \bot$. For every finite set $\Gamma$ of propositions and every proposition $A$,
the sequent $\Gamma \vdash A$ is derivable from $T$ iff every Boolean valuation $v$ of the atoms
with $v(\bot) = \mathrm{false}$ that makes every member of $T$ and every member of $\Gamma$ true
also makes $A$ true.

## Remarks

The background $T$ may be infinite; the separate context $\Gamma$ is finite. Soundness uses only truth of the axioms and hypotheses, whereas the converse uses classicality of $T$ and the existence of a countermodel when the sequent is not derivable. In this version the semantic quantifier ranges only over valuations making falsum false.

See [Boolean soundness](bool-sound-2.md), [The converse implication](derivable-in-of-forall-eval-bool.md).

## Sources

- [`Cslib.Logic.LegacyPL.Theory.derivableIn_iff_forall_evalBool`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L263-L267), the exact formal statement and proof.
- D. van Dalen, *Logic and Structure*, 4th ed., corrected second printing (2008), §1.5, Theorem 1.5.13 (classical derivability versus consequence). The formal proof identifies the soundness and countermodel directions for the stated assumptions.
