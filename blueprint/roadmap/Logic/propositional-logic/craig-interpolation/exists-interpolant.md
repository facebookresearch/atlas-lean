# Craig interpolation, semantic form

Let $A$ and $B$ be propositions such that every
Boolean valuation $v$ with $v(\bot)$ false that makes $A$ true also makes $B$ true. Then there is
a proposition $I$ whose atoms all lie among the atoms common to $A$ and $B$ together with $\bot$,
such that every valuation $v$ with $v(\bot)$ false that makes $A$ true makes $I$ true, and every
valuation $v$ with $v(\bot)$ false that makes $I$ true makes $B$ true.

## Remarks

The choice of $I$ is made once for $A,B$, before quantifying over valuations. Eliminate the ordinary atoms that occur in $A$ but not $B$ by joining their true and false substitutions. Falsum is not eliminated: it is a distinguished atom with prescribed value, and $\bot\to\bot$ supplies truth when no common ordinary atom is available. This is interpolation for formulas, not feasible interpolation for a proof system.

See [Truth after atom elimination](eval-bool-elim-atoms.md).

## Sources

- [`Cslib.Logic.LegacyPL.exists_interpolant`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Interpolation.lean#L225-L243), the exact formal statement and proof.
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (2001), §1.5, Exercises 10–11, p. 53 (eliminating a sentence symbol using truth constants, then semantic interpolation). These are exercises; the linked declaration supplies the proof for the atom convention here.
