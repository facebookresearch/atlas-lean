# Weak resolvent convergence at a nonreal parameter

Let $A_n,A$ be self-adjoint on a separable complex Hilbert space $H$, fix $z\in\mathbb C\setminus\mathbb R$, and put $R_B(z)=(B-zI)^{-1}$. If for every $x,y\in H$ one has $\langle y,R_{A_n}(z)x\rangle\to\langle y,R_A(z)x\rangle$, then for every $x\in H$ one has $\|R_{A_n}(z)x-R_A(z)x\|\to0$. The hypothesis specifies the weak limit as the resolvent of the self-adjoint operator $A$ at that same $z$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Strong operator convergence characterized by weak operator convergence](../../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md): the adjoint-times-operator products are weakly convergent by the first resolvent identity at $z$ and its conjugate; equivalently the squared norms converge on each vector.

## Expansion

Attach the conjugate-parameter resolvent identity (2.72), (2.84), used to obtain convergence of the vector norms in Lemma 6.37, p. 181.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=193), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, Lemma 6.37 and proof, p. 181; §2.4, adjoint and first resolvent identities (2.72), (2.84), pp. 83, 85; §1.6, Lemma 1.12(iv), p. 56.
