# Ergodicity of translations of the infinite torus

Write $e(x) = \exp(2\pi i x)$. Let $\mathbb T = \mathbb R/\mathbb Z$, let $a = (a_j)_{j \in \mathbb N} \in \mathbb T^{\mathbb N}$, and let $m$ be the [Haar](../../../../MeasureTheory/haar-measure/is-haar-measure.md) probability measure of the compact group $\mathbb T^{\mathbb N}$, which is the product of the Haar measures of the factors. For a finitely supported sequence $k = (k_j)$ of integers put $\chi_k(x) = e\bigl(\sum_j k_j x_j\bigr)$. Then:

1. the characters $\chi_k$ form an orthonormal basis of $L^2(m)$, and $\chi_k(x + a) = e\bigl(\sum_j k_j a_j\bigr)\, \chi_k(x)$;
2. the translation $x \mapsto x + a$ is ergodic for $m$ if and only if $\sum_j k_j a_j \ne 0$ in $\mathbb T$ for every finitely supported $k \ne 0$.

The criterion concerns the Haar measure only; other invariant measures on $\mathbb T^{\mathbb N}$ are not covered.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Stone–Weierstrass density for a separating algebra](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Invariant functions and ergodicity](../../ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md)

## Expansion

A good expansion links:

- a page saying that the product of the Haar probability measures of countably many circles is the Haar probability measure of their product;
- a page for item 1: the characters $\chi_k$ are orthonormal, their span is dense, and each is an eigenfunction of the translation;
- a page for item 2, which reads off invariant functions from their coefficients in this basis.

It also compares the statement with the exercise cited below.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.53(1–5), pp. 166–167 and 174–175 (not read; unverified), for systems with a basis of eigenfunctions.

The main result is derived here.
