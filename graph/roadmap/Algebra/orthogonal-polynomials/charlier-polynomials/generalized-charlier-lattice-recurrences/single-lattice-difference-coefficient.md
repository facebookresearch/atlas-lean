# Trailing coefficient in the generalized Charlier forward difference

Let $a,\beta>0$ be real and set $w_k=a^k/((\beta)_k k!)$ for integers $k\ge0$, using the rising factorial. Let $P_j\in\mathbb R[x]$ be monic of degree $j$ for each integer $j\ge0$, with $\sum_{k=0}^{\infty}P_j(k)P_m(k)w_k=0$ for $j\ne m$. With $P_{-1}=0$, $P_0=1$, and $r_0=0$, write the monic recurrence as $xP_j=P_{j+1}+b_jP_j+r_jP_{j-1}$ for $j\ge0$. For each integer $n\ge2$, let $B_n$ be the coefficient of $P_{n-2}$ when $P_n(x+1)-P_n(x)$ is expanded in the basis $P_0,\ldots,P_{n-1}$. Then

$$
B_n=\frac{r_n r_{n-1}}{a}.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Formally orthogonal polynomial family](../../favard-s-theorem/is-formally-orthogonal.md)
- [Favard's theorem, forward direction](../../favard-s-theorem/favard-forward.md)
- [Rising factorial](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/rising.md)

## Proof depends on

- [Two-term forward difference of monic generalized Charlier polynomials](single-lattice-forward-difference.md)
- [Pearson identity for the generalized Charlier lattice weight](single-lattice-pearson-identity.md)
- [Abel summation by parts](../../../../Combinatorics/riordan-arrays-transforms/sequence-transforms/hypersequences/sum-mul-eq-hypersequence-one-mul-add-sum.md)

## Sources

- Christophe Smet and Walter Van Assche, “Orthogonal polynomials on a bi-lattice,” Constructive Approximation 36 (2012), 215–242, doi:10.1007/s00365-011-9145-8; arXiv:1101.1817v1, Section 2.1, (2.7) and (2.13)–(2.14), pp. 6–7.
