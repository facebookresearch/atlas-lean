# Chase homomorphism of the functional-dependency chase

Let $S$ be a finite set of atoms and $\Sigma$ a finite set of functional dependencies over a relational schema, with a strict total order on variables, such that there is a [unique outcome](unique-outcome-of-the-fd-chase.md) $\mathrm{Chase}(S, \Sigma)$ among completed [chase sequences](the-chase-for-functional-dependencies-on-sets-of-atoms.md) of $S$ under $\Sigma$ and $\mathrm{Chase}(S, \Sigma) \ne \bot$. Then $h_{S, \Sigma}$ denotes the [chase homomorphism](chase-homomorphism-of-a-successful-fd-chase-sequence.md) $h_s$ of a fixed successful chase sequence $s$ of $S$ under $\Sigma$. A use of $h_{S, \Sigma}$ on individual terms refers to that fixed choice.

## Depends on

- [The chase for functional dependencies on sets of atoms](the-chase-for-functional-dependencies-on-sets-of-atoms.md)
- [Chase homomorphism of a successful functional-dependency chase sequence](chase-homomorphism-of-a-successful-fd-chase-sequence.md)
- [Unique outcome of the functional-dependency chase](unique-outcome-of-the-fd-chase.md)

## Proof depends on

None.

## Remarks

For the image identity $h_s(S) = S_n$ and image equality $h_s(S) = h_{s'}(S)$ across successful chase sequences, see [image of a successful chase homomorphism](../map-hom.md) and [termination and uniqueness](the-fd-chase-terminates-with-a-unique-result.md).

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Lemma 10.9 and the following paragraph (p. 73).
