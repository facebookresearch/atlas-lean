# Eigenfunctions give a factor map onto a rotation

Let $T$ be an ergodic measure-preserving map of a probability space $(X, \mu)$, and let $(f_j)_{j \in J}$ be a countable family of unit vectors in the complex space $L^2(\mu)$ with $f_j \circ T = \lambda_j f_j$ for numbers $\lambda_j \in \mathbb C$. Then $|\lambda_j| = 1$ and $|f_j| = 1$ almost everywhere, for every $j$. Choose measurable versions of the $f_j$ with values in the unit circle $\mathbb S^1$, and put

$$
Q = (f_j)_{j \in J} : X \to (\mathbb S^1)^J, \qquad R\bigl((z_j)_j\bigr) = (\lambda_j z_j)_j, \qquad \nu = Q_*\mu .
$$

Then $Q \circ T = R \circ Q$ almost everywhere, and $\nu$ is an $R$-invariant probability measure for which $R$ is ergodic.

The measure $\nu$ need not be the product of the Haar measures. For example, the functions $z$ and $z^2$ on the circle, for an irrational rotation, give a measure carried by the curve $\{(z, z^2)\}$, although each coordinate has Haar law.

## Depends on

None.

## Proof depends on

- [Invariant functions and ergodicity](../../ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md)

## Expansion

A good expansion links:

- a page saying that an eigenvalue of a measure-preserving map on $L^2$ has modulus one, and that an eigenfunction of an ergodic map has almost everywhere constant modulus;
- a page saying that the image of an ergodic probability measure under a factor map is invariant and ergodic.

It also compares the statement with the exercise cited below.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.53(1–5), pp. 166–167 and 174–175 (not read; unverified), for the coordinate map of a family of eigenfunctions.

The main result is derived here.
