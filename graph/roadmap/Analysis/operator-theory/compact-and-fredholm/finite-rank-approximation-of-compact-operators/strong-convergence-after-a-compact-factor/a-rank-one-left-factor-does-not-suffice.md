# A rank-one left factor does not suffice

Let $e_1=(1,0,\ldots)$ in the complex Hilbert space of square-summable sequences indexed from $1$. Let $P$ be the compact rank-one orthogonal projection $Px=\langle e_1,x\rangle e_1$, and let $B$ shift the sequence one place to the left. Despite $B^n x\to0$ for every $x$ in the Hilbert space, one has

$$
\|P B^n\|=1\qquad(n\ge1).
$$

Thus placing a compact operator *after* the strongly convergent operators does not in general give norm convergence to zero.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md): the unit ball image has compact closure.
- [The sequence space $\ell^2(\mathbb{N}, \mathbb{K})$](../../../integral-and-multiplication/ces-ro-operator/cesaro-space.md): take complex scalars and label the first coordinate by $1$.
- [Backward shift](../../../shift-toeplitz-hankel/unilateral-shift/backward-clm.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Orthogonal projection](../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md): $P$ is the orthogonal projection onto the span of the first coordinate vector.

## Proof depends on

- [Backward shift powers converge strongly but not in norm](backward-shift-powers-are-strongly-but-not-norm-null.md)
- [Pointwise action of a power of the backward shift](../../../shift-toeplitz-hankel/unilateral-shift/backward-clm-pow-apply.md)
- [Scaled rank-one operator on standard basis vectors](../../hilbert-schmidt-operators/rank-one-single-apply.md): after $B^n$ the first-coordinate projection keeps only the original $(n+1)$st coordinate, attaining norm one on $e_{n+1}$.
- [Rank-one operators on $\ell^2$ are compact](../../hilbert-schmidt-operators/is-compact-operator-rank-one.md)
- [Powers of the backward shift do not increase norms](../../../shift-toeplitz-hankel/rolewicz-backward-shifts/norm-backward-shift-clm-pow-apply-le.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.2, p. 163, example immediately after Lemma 6.9 on the order of the factors; §1.6, p. 57, (1.52) for the shifts.
