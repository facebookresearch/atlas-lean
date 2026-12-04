# Homogeneous normalization for a standard graded finite algebra

Let k be any field and S a nonzero finitely generated nonnegative graded commutative k-algebra with S0=k and generated in positive degrees, of Krull dimension d. There are algebraically independent homogeneous elements z1,…,zd of degrees at least2 such that S is finite over k[z1,…,zd].

## Proof sketch

Choose homogeneous parameters by graded prime avoidance, successively reducing the dimension. Over a finite field one need not use a generic linear form: for the finitely many relevant incomparable homogeneous primes choose a homogeneous term belonging to every other prime but not that one, raise terms to a common degree, and sum. Only one summand survives modulo each prime. After d steps the graded quotient is finite-dimensional. Lifting a finite homogeneous spanning set and reducing degree shows module finiteness over the parameter algebra. Integral dimension equality forces the d parameters to be algebraically independent. Squaring them gives degrees at least2 while preserving finiteness.

## Depends on

- [Noether normalization for nonzero finite-type commutative algebras over a field](noether-normalization.md)

## Sources

- D. Quillen, Higher Algebraic K-Theory: I, in Algebraic K-Theory I, Lecture Notes in Mathematics341, Springer,1973,85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), Lemma5.12 proof: homogeneous parameters of gr(R/tR),printed134; the explicit graded parameter argument supplies this source-used specialization.
