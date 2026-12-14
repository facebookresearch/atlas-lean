# Maps from a purely inseparable extension to a reduced ring are determined on the base

Let $L/F$ be a purely inseparable extension of fields and let $C$ be a reduced commutative ring with identity, so its only nilpotent element is zero. If two unital ring homomorphisms $L\to C$ have the same restriction to $F$, then they are equal. No $F$-algebra structure on $C$ needs to be chosen in advance.

## Sources

- The Stacks Project, [pinned Fields source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/fields.tex#L1750-L1776), [Tag 09HJ](https://stacks.math.columbia.edu/tag/09HJ), proof of Lemma 9.14.8, for uniqueness of a field map from a finite purely inseparable extension to an algebraic closure with its action on the base fixed. Arbitrary degree and reduced target rings are not part of that lemma.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable.injective_comp_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L368 "IsPurelyInseparable.injective_comp_algebraMap").
