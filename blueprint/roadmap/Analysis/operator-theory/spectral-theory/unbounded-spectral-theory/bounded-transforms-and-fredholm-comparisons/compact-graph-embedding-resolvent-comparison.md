# Compact graph inclusion is equivalent to compact self-adjoint resolvent

For a densely defined self-adjoint D on a complex Hilbert space, let $J:G_D\to H$, $(x,Dx)\mapsto x$, be the literal l2 graph inclusion. Then J is compact exactly when $(D-iI)^{-1}$ is compact. If D is odd for a bounded grading Γ preserving its domain, compact resolvent also makes the graph inclusions $G_{D_\pm}\to H_\pm$ compact.

## Proof sketch

The map V:H→G_D, x↦(R_i x,D R_i x), is bounded because D R_i=I+iR_i. The map W:G_D→H, (x,Dx)↦(D−i)x, is bounded in the l2 graph norm. The identities R_i=JV and J=R_i W prove both directions by composition with bounded maps. In the graded case, each graded graph is a closed graph subspace, and its inclusion is followed by the bounded projection to the appropriate Hilbert summand.

## Depends on

- [The graph-Hilbert realization of a closed Fredholm operator](closed-operator-graph-fredholm-realization.md)
- [Nonreal resolvents of a self-adjoint operator](../self-adjoint-nonreal-resolvent.md)

## Proof depends on

- [The bounded transform gives a unitary graph realization of an odd self-adjoint operator](odd-self-adjoint-graph-bounded-transform-unitary.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem2.18 nonreal resolvent and graph norm, pp.64,77; the two bounded factorizations are the explicit compactness deduction.
