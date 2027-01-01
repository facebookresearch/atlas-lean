# Weak operator closure of the tracial standard representation

Let $M$ be a unital von Neumann algebra with a faithful normal tracial state
$\tau$. In the completion $L^2(M,\tau)$ of $M$ for $\|x\|_2=\sqrt{\tau(x^*x)}$,
write $\widehat x$ for the vector represented by $x$. The standard
representation acts by $\pi_\tau(a)\widehat x=\widehat{ax}$ for $a,x\in M$.

The image $\pi_\tau(M)$ is a von Neumann algebra: it is closed in the weak
operator topology on $B(L^2(M,\tau))$.

## Depends on

- [Faithful normal tracial states](faithful-normal-tracial-state.md)
- [GNS completion of the state](../../representations-and-states/universal-representation/state-gnspace.md)
- [Coefficient map into the completion](../../representations-and-states/unitization-comparison/to-gns.md)
- [Left action on coefficient vectors](../../representations-and-states/unitization-comparison/gns-non-unital-star-alg-hom-to-gns.md)

## Proof depends on

- [Vanishing of vectors in the GNS completion](../../representations-and-states/gns-construction/to-gns-eq-zero-iff.md)
- [Kaplansky density theorem](../kaplansky-density-theorem/kaplansky-density-theorem.md)
- [Von Neumann's double commutant theorem](../von-neumann-bicommutant-theorem/von-neumann-double-commutant-tfae.md)
- Isometry of the standard representation, weak operator compactness of the operator-norm unit ball of $M$ and weak operator continuity of normal states on that ball.

## Expansion

Separate the compactness and continuity inputs from the proof that the image
of the unit ball is strongly closed. Apply Kaplansky density to pass from the
ball to the algebra.

## Sources

- Adrian Ioana, [*Von Neumann Algebras*](https://mathweb.ucsd.edu/~aioana/von%20Neumann%20algebras.pdf), UC San Diego graduate lecture notes, Winter 2019, Definition 2.1, Theorem 2.4 and §10.2, pp. 23–25, especially Remark 10.8(3), Theorem 10.9 and its proof, and Lemma 10.10.
- Jesse Peterson, [*Notes on von Neumann algebras*](https://math.vanderbilt.edu/peters10/teaching/spring2013/vonNeumannAlgebras.pdf), Vanderbilt University, April 5, 2013, Lemma 2.5.1, p. 28 (compactness).
