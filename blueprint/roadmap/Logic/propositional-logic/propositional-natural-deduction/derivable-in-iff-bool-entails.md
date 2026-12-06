# Soundness and completeness for classical theories

Let $T$ be a classical theory, that is,
one that derives $\neg\neg B \to B$ for every proposition $B$, where $\neg B$ abbreviates
$B \to \bot$. For every finite set $\Gamma$ of propositions and every proposition $A$, the sequent
$\Gamma \vdash A$ is derivable from $T$ iff every Boolean valuation of the atoms that makes every
member of $T$ and every member of $\Gamma$ true also makes $A$ true.

Here $\bot$ is a distinguished atom, and these valuations may make it true or false.

## Remarks

$T$ is a set of additional axioms, distinct from the finite context $\Gamma$. Being classical means that $T$ derives each instance of double-negation elimination, not that $T$ is the particular theory called CPL. The valuation domain in this version does not fix the value of falsum. For a valuation satisfying $T$ with falsum true, soundness of each double-negation instance on an atom forces that atom to be true, so no formula evaluates to false there. Omitting the restriction cannot be justified this way for an arbitrary nonclassical theory.

See [The unrestricted consequence relation](bool-entails.md), [Soundness for arbitrary axiom theories](bool-sound-2.md).

## Sources

- [`Cslib.Logic.LegacyPL.Theory.derivableIn_iff_boolEntails`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L277-L279), the exact formal statement and proof.
- D. van Dalen, *Logic and Structure*, 4th ed., corrected second printing (2008), §1.5, Theorem 1.5.13 (classical derivability versus consequence) for the textbook semantics. The unrestricted interpretation of the distinguished atom is specific to the linked calculus.
