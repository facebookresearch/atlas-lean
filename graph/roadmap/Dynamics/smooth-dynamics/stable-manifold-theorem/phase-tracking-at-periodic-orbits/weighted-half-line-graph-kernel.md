# Exponential bounds for the weighted half-line graph kernel

Let $A$ be a real $n\times n$ matrix, $n\ge1$. Choose $\alpha>0$ so that no complex eigenvalue of $A$ has real part $-\alpha$. For the weight $e^{\alpha t}$ set $B=A+\alpha I$, where $I$ is the identity. Write $\sigma(B)$ for the set of complex eigenvalues of $B$.

Let $S$ be the stable projection of $B$. In terms of $A$, it projects onto the sum of the generalized eigenspaces for eigenvalues with real part below $-\alpha$, along the sum for those with real part above $-\alpha$. Take the corresponding real subspaces, keeping conjugate pairs together. An empty sum is the zero space.

For each $0<\beta<\min_{\mu\in\sigma(B)}|\operatorname{Re}\mu|$ there is a constant $M>0$ such that the following bounds hold in the Euclidean operator norm for all real $s,t$ in the indicated ranges:

$$
\begin{aligned}
\|e^{(t-s)B}S\| &\le M e^{-\beta(t-s)} && (0\le s\le t),\\
\|e^{(t-s)B}(I-S)\| &\le M e^{-\beta(s-t)} && (0\le t\le s).
\end{aligned}
$$

The second bound covers the entire tail projection $I-S$, including the generalized eigenspaces of $A$ with real part zero. It is a bound for the shifted generator $B$, not for $A$.

## Depends on

- [Euclidean state space](../e.md)
- [Complex eigenvalues of a real linear map](../complex-eigenvalues.md)
- [Spectral projector onto a generalized eigenspace](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/projector.md)
- [Flow of a bounded linear operator](../../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/linear-flow.md)
- [The operator norm as the infimum of uniform bounds](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)

## Proof depends on

- [Jordan chain basis for an endomorphism with split characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-basis-of-charpoly-splits.md)
- [The exponential product law](../../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [Exponential of a nilpotent matrix](../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-exp-eq-sum-of-is-nilpotent.md)
- [Modulus of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [A polynomial divided by the exponential tends to zero](../../../../Analysis/asymptotic-analysis/growth-rates-and-asymptotic-scales/polynomial-growth-is-slower-than-exponential-gro/a-polynomial-divided-by-the-exponential-tends-to.md)
- [The operator norm is submultiplicative](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Laplace transform of the matrix exponential and of the state of a linear system](../../../../Analysis/control-theory/realization-theory/laplace-transform-of-the-state-of-a-linear-system.md): the bound $\|e^{tC}\|\le Ke^{at}$ for $t\ge0$, when $a$ exceeds the real part of every eigenvalue of $C$
- [Linear maps on finite-dimensional spaces are continuous](../../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md): the equivalence of norms on matrices

## Informally uses

- [Exponential decay bound for a Hurwitz matrix exponential](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/exponential-decay-bound-for-hurwitz-matrix-exponential.md)

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version, [§9.1, (9.2) and Theorem 9.2, (9.4)–(9.6), pp. 253–254](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=264), for the spectral subspaces and rates; [§9.2, (9.14)–(9.15) and proof of Theorem 9.3, pp. 257–258](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=268), for the kernel estimate following (9.17) and the change of variables after (9.19) with generator $A+\alpha I$.
- Gerald Teschl, same edition, [§3.1, (3.7)–(3.9) and (3.14)–(3.18), pp. 60–62](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=71), for the matrix norm and the exponential in Jordan coordinates; [§3.2, Corollary 3.6 and its proof, (3.44), p. 71](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=82), for the strict decay rate.
