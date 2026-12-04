# Weak subseries convergence makes every subseries norm Cauchy

If \((x_i)\) is weakly subseries convergent in a real Banach E, then for every J⊆N the prefixes \(\sum_{i<N,\ i\in J}x_i\) are norm Cauchy.

## Proof outline

Otherwise choose disjoint successive index blocks with norms at least ε. Norming dual functionals on the block sums are uniformly bounded. Diagonalize them on the closed span of the countable series, and subtract the limit functional. Uniform vanishing on unordered partial sums makes the differences small on the blocks; the scalar absolute coefficient sum of the limit makes its tail-block values small. This contradicts the norming lower bound.

## Depends on

- [Weak convergence of every subseries](weak-subseries-convergence.md)

## Proof depends on

- [Bounded dual sequences converge on a closed separable subspace after extraction](bounded-dual-sequence-diagonal.md)
- [Bounded dual sequences vanish uniformly on unordered partial sums](unordered-partial-sums-uniform-vanishing.md)
- [Every scalar coefficient sequence is absolutely summable](scalar-subseries-absolute-summability.md)
- [Hahn–Banach extension with the same norm](../../../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)
- [The closed span of a countable series is separable](countable-series-span-separable.md)

## Sources

- C. W. McArthur, On a theorem of Orlicz and Pettis, Pacific Journal of Mathematics 22(2) (1967), 297–302. [Source edition](https://msp.org/pjm/1967/22-2/pjm-v22-n2-p12-p.pdf). Lemma1 and proof of Theorem1, pp298–300.
