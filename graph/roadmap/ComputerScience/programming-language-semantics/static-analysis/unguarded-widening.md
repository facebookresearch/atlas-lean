# Unguarded widening reaches a pre-fixed point

Let $L$ be a complete lattice with least element $\bot$, let $F:L\to L$ be monotone, and let $\nabla$ be a widening for arbitrary input sequences on $L$. Starting from $X_0=\bot$, apply the same update at every step:

$$
X_{n+1}=X_n\mathbin{\nabla}F(X_n)\qquad(n\ge 0).
$$

The sequence is nondecreasing and eventually constant. Its eventual value $A$ is a pre-fixed point and bounds the least fixed point $\operatorname{lfp}(F)$ of $F$ from above:

$$
F(A)\le A,\qquad \operatorname{lfp}(F)\le A.
$$

## Depends on

- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Widening for arbitrary input sequences](arbitrary-input-widening.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

- [The least fixed point is the least pre-fixed point](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp-le.md)

## Sources

- G. Gange, J. A. Navas, P. Schachte, H. Søndergaard and P. J. Stuckey, [*Dissecting Widening: Separating Termination from Information*](https://jorgenavas.github.io/papers/isolated-widening-APLAS19.pdf), APLAS 2019, §2, (3)–(5), p. 4 of the authors' copy, for the unguarded update and convergence.
- G. Amato, S. Di Nardo Di Maio, M. C. Meo and F. Scozzari, [*Descending chains and narrowing on template abstract domains*](https://www.sci.unich.it/~amato/papers/actainf16.pdf), Acta Informatica 55 (2018), §1, p. 2 and §2, p. 6 of the accepted manuscript, for widening at every equation of a monotone system and the bound on its least solution. Their term for $F(A)\le A$ is *post-fixpoint*.
- P. Cousot and R. Cousot, [*Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf), POPL 1977, §9.1.1, p. 245, for the least fixed point bound from $F(A)\le A$.
