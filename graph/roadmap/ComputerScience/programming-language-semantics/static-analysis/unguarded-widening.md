# Unguarded widening reaches a pre-fixed point

Let $L$ be a complete lattice with least element $\bot$, let $F:L\to L$ be any map, and let $\nabla$ be a widening for arbitrary input sequences on $L$. Starting from $X_0=\bot$, apply the same update at every step:

$$
X_{n+1}=X_n\mathbin{\nabla}F(X_n)\qquad(n\ge 0).
$$

The sequence is nondecreasing and stabilizes at a pre-fixed point $A$, so $F(A)\le A$. Neither conclusion requires monotonicity of $F$. If $F$ is monotone, its least fixed point satisfies $\operatorname{lfp}(F)\le A$.

## Depends on

- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Widening for arbitrary input sequences](arbitrary-input-widening.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

- [The least fixed point is the least pre-fixed point](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp-le.md)

## Related results

- [Widening and narrowing operators on a partial order](widening-and-narrowing/operators.md): for monotone $F$, the widening condition on increasing inputs suffices for this iteration.
- [Guarded widening iteration reaches a sound bound](widening-and-narrowing/upward.md): a variant that stops widening when the current value bounds its image.

## Sources

- G. Gange, J. A. Navas, P. Schachte, H. Søndergaard and P. J. Stuckey, [*Dissecting Widening: Separating Termination from Information*](https://jorgenavas.github.io/papers/isolated-widening-APLAS19.pdf), APLAS 2019, §2, Definition 1, (3)–(5) and the discussion after Figure 2, pp. 3–6 of the authors' copy, for the unguarded update, its convergence with arbitrary inputs and the increasing-input condition for monotone maps.
- G. Amato, S. Di Nardo Di Maio, M. C. Meo and F. Scozzari, [*Descending chains and narrowing on template abstract domains*](https://www.sci.unich.it/~amato/papers/actainf16.pdf), Acta Informatica 55 (2018), §1, p. 2 and §2, p. 6 of the accepted manuscript, for widening at every equation of a monotone system and the bound on its least solution. Their term for $F(A)\le A$ is *post-fixpoint*.
- P. Cousot and R. Cousot, [*Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf), POPL 1977, §9.1.1, p. 245, for the least fixed point bound from $F(A)\le A$.
