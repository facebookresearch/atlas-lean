# Maps into a perfect field extend uniquely across a purely inseparable extension

For a purely inseparable field extension $L/F$ and any perfect field $C$, restriction gives a bijection from the unital ring homomorphisms $L\to C$ to the unital ring homomorphisms $F\to C$. Thus each specified map on the base field has exactly one extension to $L$.

## Sources

- The Stacks Project, [pinned Fields source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/fields.tex#L1750-L1776), [Tag 09HJ](https://stacks.math.columbia.edu/tag/09HJ), proof of Lemma 9.14.8, for a finite purely inseparable extension and an algebraic closure as target. The pinned result allows any perfect field as target and does not assume finite degree.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable.bijective_comp_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L390 "IsPurelyInseparable.bijective_comp_algebraMap").
