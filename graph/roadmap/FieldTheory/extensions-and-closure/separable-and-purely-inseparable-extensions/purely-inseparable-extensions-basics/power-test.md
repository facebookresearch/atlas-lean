# The elementwise power test for pure inseparability

Let $F$ be a field of exponential characteristic $q$, where $q=1$ in characteristic zero and $q=p$ in characteristic $p>0$. Let $B$ be a nonzero associative unital $F$-algebra with cancellation by nonzero factors on both sides; $B$ need not be commutative or a field. Write $i:F\to B$ for the structure map. Then $B$ is purely inseparable over $F$ if and only if, for every $x\in B$, there is an integer $n\ge0$ for which $x^{q^n}\in i(F)$. The exponent may depend on $x$.

## Sources

- The Stacks Project, [pinned Fields source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/fields.tex#L1580-L1593), [Tag 09HE](https://stacks.math.columbia.edu/tag/09HE), Definition 9.14.1, for a field as the top algebra; its characteristic-zero case is the trivial extension.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isPurelyInseparable_iff_pow_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L209 "isPurelyInseparable_iff_pow_mem"), [ExpChar](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Defs.lean#L330 "ExpChar").
