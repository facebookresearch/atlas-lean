# Craig interpolation for classical natural deduction

Let $A$ and $B$ be propositions such
that $A \to B$ is derivable without assumptions in classical propositional logic $\mathrm{CPL}$
(natural deduction with the axioms $\neg\neg C \to C$). Then there is a proposition $I$ whose
atoms all lie among the atoms common to $A$ and $B$ together with $\bot$, such that $A \to I$
and $I \to B$ are both derivable without assumptions in $\mathrm{CPL}$.

## Remarks

The premise is the judgment $\vdash_{\mathrm{CPL}}(A\to B)$, not a derivation in an arbitrary theory $T$. The same interpolant witnesses both conclusions. It may use the distinguished falsum atom even when the inputs have no common ordinary atom. No bound on the size of the interpolant or its construction time is asserted.

See [Semantic interpolation](exists-interpolant.md), [Truth-table completeness](../propositional-natural-deduction/derivable-in-cpl-iff.md).

## Sources

- [`Cslib.Logic.LegacyPL.exists_interpolant_cpl`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Interpolation.lean#L257-L263), the exact formal statement and proof.
- D. van Dalen, *Logic and Structure*, 4th ed., corrected second printing (2008), §1.5, Exercises 14–15, p. 48 (the derivability form of propositional interpolation). The printed problem is not a proof for this particular natural-deduction calculus.
