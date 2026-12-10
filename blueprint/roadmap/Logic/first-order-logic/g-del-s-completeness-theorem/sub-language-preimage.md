# Preimage of a finite set of formulas in its sublanguage

Let $L$ be a first-order
language. For a finite set $F$ of formulas of $L$ with free variables in $\mathbb{N}$, this is
the set of those formulas $\psi_0$ of the sublanguage of $L$ on the symbols occurring in $F$,
with free variables in $\mathbb{N}$, whose image under the inclusion of that sublanguage into
$L$ belongs to $F$.

## Sources

- [`Cslib.Logic.FOL.subLanguagePreimage`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L585-L586), the exact formal definition.
- Background: H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd ed., Chapter V, on consistency and model existence. The exact finite-sublanguage construction here is given by the formal declaration above; this citation does not attribute the implementation lemma to the textbook.
