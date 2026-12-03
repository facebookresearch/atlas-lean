# Haagerup operator-space tensor product

For operator spaces $E,F$ and $t=[t_{ij}]\in M_n(E\odot F)$, set
$\|t\|_h=\inf\{\|x\|\|y\|:t_{ij}=\sum_{k=1}^N x_{ik}\otimes y_{kj},\ x\in M_{n,N}(E),\
y\in M_{N,n}(F)\}$. The completion with these matrix norms is $E\otimes_h F$. At level
one the norm is the infimum of the product of a row norm and a column norm over finite
tensor decompositions.

## Construction

The source checks that these factorization norms give an operator-space structure, using
Ruan representation (or the full free-product realization).

## Depends on

- [Concrete operator spaces](../matrix-norms-and-complete-boundedness/concrete-operator-space.md)
- [Row operator spaces](../matrix-norms-and-complete-boundedness/row-operator-space.md)
- [Column operator spaces](../matrix-norms-and-complete-boundedness/column-operator-space.md)

## Proof depends on

- [Ruan representation theorem](../matrix-norms-and-complete-boundedness/ruan-representation.md)

## Sources

- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), §14, equations (14.1)–(14.3), author p. 47.
