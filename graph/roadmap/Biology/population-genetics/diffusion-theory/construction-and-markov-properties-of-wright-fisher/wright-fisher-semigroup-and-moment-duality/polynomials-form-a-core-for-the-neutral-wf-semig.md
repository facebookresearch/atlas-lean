# Polynomials form a core for the neutral Wright–Fisher semigroup

Let $(P_t)_{t\ge 0}$ be the neutral Wright–Fisher semigroup without selection or mutation on $E=C([0,1],\mathbb R)$ with the uniform norm. Write $A$ for its generator and $\mathcal P$ for the restrictions of real polynomials to $[0,1]$.

Then $\mathcal P$ is a core for $A$. More precisely, the graph of $A$ is the closure in $E\times E$ of

$$\bigl\{(p,\mathcal L_0 p):p\in\mathcal P\bigr\},\qquad
(\mathcal L_0 p)(x)=\tfrac12 x(1-x)p''(x)\quad (0\le x\le 1).$$

## Depends on

- [Neutral Wright–Fisher diffusion semigroup](wf-semigroup.md)
- [Neutral Wright–Fisher generator on polynomials](poly-generator.md)
- [Polynomials in one variable](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Identity at time zero](wf-semigroup-zero.md)
- [Semigroup law](wf-semigroup-add.md)
- [Contraction property](norm-wf-semigroup-le.md)
- [Strong continuity at zero](tendsto-wf-semigroup-nhds-ge-zero.md)
- [Closedness of the generator in the necessity half of Hille–Yosida](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/necessity-half-of-hille-yosida-generators-of-con.md)
- [Weierstrass approximation on the unit interval](dense-polynomial-functions.md)
- [Agreement with the dual semigroup on polynomials](wf-semigroup-to-continuous-map-on.md)
- [Generator of the Wright–Fisher diffusion on polynomials](tendsto-wf-semigroup-sub-div.md)
- [Invariant subspace criterion for generator cores](../../../../../Analysis/operator-theory/invariant-subspace-criterion-for-semigroup-cores.md)

## Sources

- Charles L. Epstein and Rafe Mazzeo, *Wright–Fisher Diffusion in One Dimension*, SIAM Journal on Mathematical Analysis 42 (2010), 568–608. Numbering follows [arXiv:0907.3881v1](https://arxiv.org/pdf/0907.3881v1#page=39), §10, Proposition 14 (Nelson), p. 39: the criterion for an arbitrary dense invariant subspace of the generator domain, here with $D=\mathcal P$.
- Rick Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), §7.2, Example 7.4, equation (7.2), p. 253 of the [author's second edition](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf#page=262), for the generator normalization with selection parameter $\gamma=0$.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 1, Section 3 (cores) and Chapter 8.
- W. Feller, The parabolic differential equations and the associated semi-groups of transformations, *Ann. of Math.* 55 (1952), 468–519, <https://doi.org/10.2307/1969644> (generator domains).
