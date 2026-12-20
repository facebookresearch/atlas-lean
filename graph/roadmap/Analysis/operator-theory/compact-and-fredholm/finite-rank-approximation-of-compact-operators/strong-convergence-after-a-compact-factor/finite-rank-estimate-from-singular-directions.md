# Finite-rank estimate from singular directions

Let $H$ be a separable complex Hilbert space, with the inner product linear in the second argument. Suppose a finite-rank operator $F$ is given by

$$
Fx=\sum_{j=1}^N s_j\langle v_j,x\rangle u_j,
$$

where $s_j>0$ and $(v_j)$ and $(u_j)$ are orthonormal families (within each family the inner products are $1$ on the diagonal and $0$ off it). If $A_n$ are bounded operators on $H$ with $\|A_n x\|\to0$ for every fixed $x\in H$, then

$$
\|A_n F\|^2\le\sum_{j=1}^N s_j^2\|A_n u_j\|^2\longrightarrow0.
$$

The norm on the left is the operator norm over all unit inputs.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Attach finite Bessel inequality (1.11), p. 45, for the input family $(v_j)$ in the estimate following (6.7) in the proof of Lemma 6.9, p. 162.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=174), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.2, p. 162, finite-rank estimate in the proof of Lemma 6.9, (i) ⇒ (ii), using the expansion (6.7) of Theorem 6.7, p. 161; §1.2, p. 48, separability convention.
