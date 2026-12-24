# Two-term forward difference of monic generalized Charlier polynomials

Let $a,\beta>0$ be real and set $w_k=a^k/((\beta)_k k!)$ for integers $k\ge0$, using the rising factorial. For each integer $j\ge0$, let $P_j\in\mathbb R[x]$ be monic of degree $j$, with $\sum_{k=0}^{\infty}P_j(k)P_m(k)w_k=0$ whenever $j\ne m$. For each integer $n\ge2$ there is a real number $B_n$ such that, for every real $x$,

$$
P_n(x+1)-P_n(x)=nP_{n-1}(x)+B_nP_{n-2}(x).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Formally orthogonal polynomial family](../../favard-s-theorem/is-formally-orthogonal.md)
- [Rising factorial](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/rising.md)

## Proof depends on

- [Pearson identity for the generalized Charlier lattice weight](single-lattice-pearson-identity.md)
- [Abel summation by parts](../../../../Combinatorics/riordan-arrays-transforms/sequence-transforms/hypersequences/sum-mul-eq-hypersequence-one-mul-add-sum.md)

## Sources

- Christophe Smet and Walter Van Assche, “Orthogonal polynomials on a bi-lattice,” Constructive Approximation 36 (2012), 215–242, doi:10.1007/s00365-011-9145-8; arXiv:1101.1817v1, Section 2.1, Lemma 1, (2.5), p. 5.
