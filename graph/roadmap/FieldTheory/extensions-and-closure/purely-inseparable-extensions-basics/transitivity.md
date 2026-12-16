# Transitivity of pure inseparability

Suppose $F\to E\to L$ are field maps and their composite gives the extension $L/F$. If $E/F$ and $L/E$ are both purely inseparable, then $L/F$ is purely inseparable.

## Sources

- The Stacks Project, [pinned Fields source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/fields.tex#L1639-L1649), [Tag 09HG](https://stacks.math.columbia.edu/tag/09HG), Lemma 9.14.3 and proof.
- Keith Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), Corollary B.4, pp. 14–15, converse direction. Its proof uses Theorem B.3, whose power criterion is stated for finite extensions in positive characteristic; the Stacks lemma cited above does not assume finiteness.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable.trans](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L258 "IsPurelyInseparable.trans").
