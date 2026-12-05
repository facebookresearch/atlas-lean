# A reflexive coequalizer presentation by free graded modules

Every $\mathbb Z$-graded module $N$ over a commutative $\mathbb Z$-graded coefficient ring
$A$ is the coequalizer of a reflexive pair of degree-preserving maps between
free graded modules, with homogeneous bases of arbitrary cardinality.

## Proof sketch

Take the direct sum $F_0$ of shifts of $A$ on the homogeneous elements of $N$,
with the graded surjection $\epsilon:F_0\to N$ sending each generator to its
indexing element. Take the analogous free module $F_1$ on the homogeneous
elements of $\ker(\epsilon)$ and let $d:F_1\to F_0$ be its composite with the
inclusion. The pair $F_0\oplus F_1\rightrightarrows F_0$ given by projection
and projection plus $d$ has the common section $x\mapsto(x,0)$. The
coequalizer is $\operatorname{coker}(d)=N$.

## Depends on

- [A graded module over a commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)

## Sources

- Tobias Barthel and Martin Frankland, [*Completed power operations for Morava E-theory*](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), *Algebraic & Geometric Topology* 15 (2015), 2065–2131, [DOI 10.2140/agt.2015.15.2065](https://doi.org/10.2140/agt.2015.15.2065), proof of Corollary 4.2, p. 2086, the free presentation of an arbitrary coefficient module.
