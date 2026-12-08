# Homogeneous normalization for a standard graded finite algebra

Let $k$ be any field and let $S$ be a nonzero finitely generated nonnegatively
graded commutative $k$-algebra with $S_0=k$, generated in positive degrees.
If $S$ has Krull dimension $d$, there are algebraically independent homogeneous
elements $z_1,\ldots,z_d$ of degrees at least two such that $S$ is finite over
$k[z_1,\ldots,z_d]$.

## Proof sketch

Choose positive-degree homogeneous parameters by prime avoidance, decreasing
the dimension of the successive graded quotient. For the incomparable
homogeneous minimal primes of maximum positive dimension, choose for each
prime a positive-degree homogeneous element in every other prime but not in
that prime. Raise these elements to a common degree and sum them. Exactly
one summand survives modulo each prime, so this choice works over finite
fields as well.

When the graded quotient has dimension zero, ordinary Noether normalization
makes it finite-dimensional over $k$. Lift a finite homogeneous spanning set
and reduce degree to get module finiteness over the parameter subalgebra.
Integral dimension equality then forces exactly $d$ parameters and their
algebraic independence. Replacing them by their squares preserves finiteness
and algebraic independence and gives the required degrees.

## Depends on

None.

## Proof depends on

- [Noether normalization for nonzero finite-type commutative algebras over a field](noether-normalization.md)

## Sources

- S. Kolins, *Notes for Algebraic Methods in Combinatorics*, Cornell University, Fall 2008 — [course notes](https://pi.math.cornell.edu/~eranevo/homepage/FaceRingNotes.pdf), Lemma 1.21(1), p. 11, for homogeneous normalization over any field.
- D. Quillen, *Higher Algebraic K-Theory: I*, in *Algebraic K-Theory I*, Lecture Notes in Mathematics 341, Springer, 1973, pp. 85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), proof of Lemma 5.12, printed p. 134, for the degree-at-least-two parameters used in geometric presentation.
