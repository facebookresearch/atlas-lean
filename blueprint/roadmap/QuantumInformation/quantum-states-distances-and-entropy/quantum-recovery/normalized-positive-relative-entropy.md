# Relative entropy with a nonnormalized positive reference

For nonzero positive semidefinite X and positive semidefinite Y,
define D_N(X||Y)=Tr[X(log₂X−log₂Y)]/Tr X when supp X⊆supp Y, and +∞ otherwise. This is
Fawzi–Renner’s normalized-positive-operator convention, which is invariant under common
positive scaling of X,Y. For states it agrees with the stated Umegaki convention.

## Construction

Restrict logarithms to supports. The first argument must have positive trace; common
scaling contributes equal scalar logarithms which cancel.

## Depends on

- [Support inclusion and Umegaki relative entropy](../quantum-relative-entropy/umegaki-relative-entropy.md)

## Sources

- Omar Fawzi and Renato Renner, Quantum conditional mutual information and approximate Markov chains, Communications in Mathematical Physics 340 (2015), 575–611 — [checked edition](https://doi.org/10.1007/s00220-015-2466-x), §2, equation 16, author-copy p.5.
