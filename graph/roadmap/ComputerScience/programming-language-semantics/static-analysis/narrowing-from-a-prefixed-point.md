# Narrowing from a pre-fixed point of a monotone map

Let $L$ be a complete lattice and $F:L\to L$ monotone. Let $\Delta$ be a narrowing on ordered pairs of bounds in $L$. From any pre-fixed point $A$ of $F$, meaning $F(A)\le A$, form

$$
Y_0=A,\qquad Y_{n+1}=Y_n\mathbin{\Delta}F(Y_n)\qquad(n\ge 0).
$$

Every step is defined. The sequence is eventually constant, and at every index $n\ge 0$ it satisfies

$$
\operatorname{lfp}(F)\le F(Y_n)\le Y_{n+1}\le Y_n,
$$

where $\operatorname{lfp}(F)$ denotes the least fixed point of $F$. Monotonicity of $F$ ensures that each iterate remains a pre-fixed point and that the least fixed point bound holds.

## Depends on

- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Narrowing on ordered pairs of bounds](narrowing-on-ordered-pairs.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

- [The least fixed point is the least pre-fixed point](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp-le.md)
- [The least fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Related results

- [Widening and narrowing operators on a partial order](widening-and-narrowing/operators.md): for monotone $F$, the narrowing condition on decreasing inputs suffices for this iteration.
- [Narrowing improves a bound while retaining inductiveness](widening-and-narrowing/downward.md): the version for maps preserving suprema of increasing $\omega$-chains.

## Sources

- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, §4, (10)–(12), and appendix, Proposition 34, for the decreasing-input condition and the related continuous case.
- P. Cousot and R. Cousot, [*Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf), POPL 1977, §9.1.1, p. 245, and §§9.3–9.3.2 and 9.3.4, pp. 247–248, for the least fixed point bound, the decreasing iteration and termination.
- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, authors' revision of 21 January 2026, §13.9.2, pp. 274–275, for the update from any pre-fixed point, preservation of the pre-fixed point condition and the stopping test.
