# Recovering an operator from expectation intensities

For a bounded operator $T$ on a nonzero complex Hilbert space with inner product linear in its second entry, define the reading $I_T(\rho)=|\operatorname{tr}(\rho T)|^2$. The probes used below are only pure states $P_x$ (orthogonal projections onto unit vectors) and equal binary mixtures $(P_x+P_y)/2$. Thus their unsquared complex expectations are respectively $z_x=\langle x,Tx\rangle$ and $(z_x+z_y)/2$. The labels of the probes are known. A common unimodular factor on $T$, and replacement of $T$ by its adjoint, are invisible.

- **Finite reconstruction.** On $\mathbb C^d$, the intensities of $m=d^2$ prescribed pure probes, the pure states at the standard basis vectors $e_j$ and at $(e_j+e_k)/\sqrt2$ and $(e_j+ie_k)/\sqrt2$ for $j<k$, and at most two adaptive rounds of equal binary mixtures of those probes determine $T$ up to exactly these alternatives. At most $m-1$ additional readings are needed in the first round and $\max(0,m-2)$ in the second. No randomness, normality, or rank assumption is needed.
- **Exact pure data.** In arbitrary dimension, $I_T(P_x)=I_S(P_x)$ for every unit $x$ if and only if $S=\eta T$ or $S=\eta T^*$ for some $|\eta|=1$. This does **not** say that the finite prescribed pure probes suffice without their mixtures.
- **Uniform stability.** If $|I_T(\rho)-I_S(\rho)|\le\epsilon$ for all pure probes and all equal binary mixtures of pure probes, then

$$\min_{|\eta|=1}\min\{\|S-\eta T\|,\|S-\eta T^*\|\}\le 60\sqrt\epsilon.$$

The constant is independent of the dimension and operator norms. The power $1/2$ cannot be improved, even for $2\times2$ unitaries arbitrarily close to the identity. The stability hypothesis is a bound on the **squared** readings over all the indicated probes, not on a finite noisy reconstruction.

## Depends on

- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Aronszajn's theorem](../../hilbert-spaces/positive-definite-kernels/is-pos-def-kernel-iff-exists-feature-map.md)
- [Gauss's lemma: a product of primitive polynomials is primitive](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/product-of-primitive-polynomials.md)
- [Operator norm at most twice the numerical radius](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/norm-le-two-mul-numerical-radius.md)

## Related topics

- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md): standard vector phase retrieval identifies only a global scalar phase; expectation intensities of an operator also admit the adjoint alternative.

## Expansion

A good expansion links:

- the polarization identity for a sesquilinear form on a complex vector space, so that a bounded operator $D$ with $\langle x,Dx\rangle=0$ for every $x$ is zero (Teschl, §2.2, (2.16)–(2.17), printed p. 67);
- the real-orthogonal maps of the plane $\mathbb C$ are exactly $z\mapsto\eta z$ and $z\mapsto\eta\bar z$ with $|\eta|=1$;
- a complex polynomial in several variables that vanishes on all real points is zero;
- [Polynomial rings in any set of variables over a unique factorization domain are unique factorization domains](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomials-in-several-variables-over-a-field.md);
- a family of closed subsets of a compact space whose finite intersections are nonempty has nonempty intersection.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=79), §2.2, (2.16)–(2.17), printed p. 67, for the quadratic form $x\mapsto\langle x,Tx\rangle$ of an operator. The main result is derived here.
