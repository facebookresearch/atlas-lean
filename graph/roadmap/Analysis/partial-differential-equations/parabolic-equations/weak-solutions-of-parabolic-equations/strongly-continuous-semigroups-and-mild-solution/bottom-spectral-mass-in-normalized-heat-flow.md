# Normalized heat flow at the bottom of a state’s spectral support

Let $H$ be a nonnegative self-adjoint operator on a separable complex Hilbert space, $P$ its spectral resolution (the projection-valued measure on the Borel sets of $\mathbb R$ with $H=\int\lambda\,dP(\lambda)$), $e^{-tH}=\int e^{-t\lambda}\,dP(\lambda)$ for $t\ge0$, and $v$ a unit vector. Put $\mu(B)=\|P(B)v\|^2$ and $b=\inf\operatorname{supp}\mu$, where $\operatorname{supp}\mu$ is the closed set of points whose every open neighbourhood has positive $\mu$-mass. This is the lowest energy **seen by the initial state**, which need not be the bottom of the full spectrum. Define $w_t=e^{-tH}v/\|e^{-tH}v\|$ for $t>0$. Then

$$
 -\frac1t\log\|e^{-tH}v\|\longrightarrow b,\qquad
 m(t):=\langle w_t,Hw_t\rangle\longrightarrow b\qquad(t\to\infty),
$$

and $m'(t)=-2\|(H-m(t)I)w_t\|^2$ for $t>0$. The direction of the heat flow has two different limits:

- If $\mu(\{b\})>0$, then $w_t$ converges in norm to $P(\{b\})v/\|P(\{b\})v\|$. No gap above $b$ is required.
- If $\mu(\{b\})=0$, then $w_t$ converges weakly to zero: $\langle y,w_t\rangle\to0$ for every vector $y$. No sequence of these unit vectors with times tending to infinity converges in norm, even if $b$ is an eigenvalue for other initial states.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Heat evolution for a nonpositive self-adjoint operator](spectral-heat-evolution.md)
- [Weak convergence gives convergence under every functional](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/forall-tendsto-of-tendsto-weak-space.md)
- [Positive mass in every neighbourhood](../../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Smoothing bound for the spectral heat semigroup](smoothing-bound-for-the-spectral-heat-semigroup.md)
- [Domain inclusion for an unbounded Borel function](../../../../operator-theory/spectral-theory/partial-hilbert-operators/bounded-commutants-and-the-borel-calculus/domain-inclusion-for-an-unbounded-borel-function.md), for the domain of $H$ by square integrability, and for the value of $H$ as the norm limit of bounded truncations
- [Scalar coefficient identity of the spectral integral](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md), for $\langle y,\varphi(H)y\rangle$
- [Squared norm of a bounded spectral integral on a vector](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integrals-against-the-spectral-measure-of-a-vector.md), for $\|\varphi(H)y\|^2$
- [Product preservation by spectral integration](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integral-mul.md)
- [The decay rate of a Laplace transform at the bottom of the support](decay-rate-of-a-laplace-transform-at-the-bottom-of-the-support.md), for the logarithmic limit
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for the derivatives of $\|e^{-tH}v\|^2$
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the norm limit in the atom case

## Expansion

The prerequisites have pages, listed above; the support of $\mu$ and its conull property are on main's pages linked from the page on the Laplace transform. No further steps need pages.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.61) and the paragraph following it, printed p. 112, for the support of a scalar measure in terms of its growth points.

- W. Bao and Q. Du, *Computing the ground state solution of Bose–Einstein condensates by a normalized gradient flow*, SIAM J. Sci. Comput. 25 (2004), 1674–1697, §2.1, Theorem 2.1(iii) and (2.9); §2.2, Theorem 2.2, (2.13) and (2.15) (arXiv:cond-mat/0303241). In the linear Schrödinger case, the energy of the normalized flow decreases, with derivative minus twice the squared norm of its time derivative. The general self-adjoint spectral identity and the bottom-mass alternatives here are derived in the description.
