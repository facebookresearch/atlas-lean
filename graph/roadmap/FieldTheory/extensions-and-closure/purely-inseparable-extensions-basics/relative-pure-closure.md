# The purely inseparable elements form an intermediate field

Let $L/F$ be any field extension and put $q=1$ if $F$ has characteristic zero, $q=p$ if it has characteristic $p>0$. The following subset, with the field operations inherited from $L$, is an intermediate field between $F$ and $L$:

$$
\{x\in L : x^{q^n}\in F\text{ for some integer }n\ge0\}.
$$

This is the relative perfect closure of $F$ in $L$.

## Sources

- The Stacks Project, [pinned Fields source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/fields.tex#L1651-L1666), [Tag 09HH](https://stacks.math.columbia.edu/tag/09HH), Lemma 9.14.4 and proof, for the subfield of purely inseparable elements; the power convention is in Definition 9.14.1, Tag 09HE.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [perfectClosure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/PerfectClosure.lean#L59 "perfectClosure"), [mem_perfectClosure_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/PerfectClosure.lean#L69 "mem_perfectClosure_iff").
