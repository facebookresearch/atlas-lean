# The inclusion of the sublanguage of a finite set of formulas is injective

Let $L$ be a
first-order language. For every finite set $F$ of formulas of $L$ with free variables in
$\mathbb{N}$, the inclusion into $L$ of the sublanguage of $L$ on the symbols occurring in $F$
is injective on function symbols and on relation symbols.

## Sources

- [`Cslib.Logic.FOL.subLanguageIncl_injective`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L284-L287), the exact formal statement and proof.
- Background: H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd ed., Chapter V, on consistency and model existence. The exact finite-sublanguage construction here is given by the formal declaration above; this citation does not attribute the implementation lemma to the textbook.
