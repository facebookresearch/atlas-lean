# Symbols of a generated sublanguage occur in the generating formulas

Let $L$ be a
first-order language and $F$ a finite set of $L$-formulas with free variables in $\mathbb{N}$. The
map from the symbols of the sublanguage of $L$ on the symbols occurring in $F$ to the symbols of
$L$ sends every symbol of that sublanguage to a symbol occurring in some formula of $F$.

## Sources

- [`Cslib.Logic.FOL.mem_subLanguageSymbolsTo`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L629-L637), the exact formal statement and proof.
- Background: H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd ed., Chapter V, on consistency and model existence. The exact finite-sublanguage construction here is given by the formal declaration above; this citation does not attribute the implementation lemma to the textbook.
