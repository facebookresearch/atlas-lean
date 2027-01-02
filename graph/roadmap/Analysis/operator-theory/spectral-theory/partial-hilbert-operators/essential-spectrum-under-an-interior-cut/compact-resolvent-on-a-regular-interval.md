# Compact resolvent on an interval with two regular endpoints

On a bounded open interval $I=(a,c)$ take real coefficients with $p^{-1},q,r\in L^1(I)$ and $p,r>0$ almost everywhere, so that both endpoints are [regular](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/regularity-at-one-endpoint.md). Let $A_0$ be the compactly supported restriction of $\tau f=r^{-1}(-(pf')'+qf)$ in $L^2(I,r\,dx)$: its vectors are the compactly supported members of the maximal domain, where $f,pf'$ have locally absolutely continuous representatives and $\tau f\in L^2(I,r\,dx)$.

Then:

1. The Dirichlet realization $B$, the restriction of $\tau$ to the members $f$ of the maximal domain with $f(a)=f(c)=0$ (traces of the continuous extension to $[a,c]$), is a self-adjoint extension of $A_0$.
2. Every self-adjoint extension $A$ of $A_0$, in particular $B$, has compact resolvent: $(A-zI)^{-1}$ is compact for every $z$ in the resolvent set of $A$. In particular $\sigma_{\rm ess}(A)=\varnothing$: the spectrum of $A$ consists of isolated eigenvalues of finite multiplicity.

So self-adjoint realizations exist, and the Dirichlet realization is one of them.

No boundary condition is fixed; the assertion holds for separated and for coupled conditions at $a$ and $c$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Regularity of a Sturm–Liouville endpoint](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/regularity-at-one-endpoint.md)
- [Maximal domain of the Sturm–Liouville expression](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/maximal-domain-in-the-weighted-square-integrable-space.md)
- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)

## Proof depends on

- [A regular endpoint is limit circle](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/regular-endpoints-are-limit-circle.md) and [continuous traces at a regular endpoint](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/continuous-traces-at-a-regular-endpoint.md), for the solutions of $\tau u=iu$ up to the endpoints
- [Sturm–Liouville initial data at an interior point](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/initial-data-at-an-interior-point.md)
- [Wronskian at a regular Sturm–Liouville endpoint](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/wronskian-at-a-regular-endpoint.md), [Lagrange identity at the endpoints](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/lagrange-identity-at-the-endpoints.md) and [on an interior subinterval](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/interior-lagrange-identity-in-quasi-derivatives.md)
- [Maximal adjoint of the compactly supported realization](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/minimal-and-maximal-sturm-liouville-domains/maximal-adjoint-of-the-compactly-supported-realization.md), for the density of the domain of $A_0$ and for $A_0^*$ as the maximal realization
- [Surjectivity at conjugate shifts implies self-adjointness](../quadratic-forms-and-friedrichs-extension/surjective-shifts-imply-self-adjointness.md), for item 1
- [Operators determined by square-integrable kernels](../../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md), for the compactness of the Green operator: its kernel is continuous on $[a,c]^2$, hence square integrable for the finite measure $r(x)\,dx\otimes r(y)\,dy$
- [Finite-rank operators are compact](../../spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md) and [compact operators as a closed star ideal](../../../compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md), for the resolvent of a general extension
- [First resolvent identity for a closed operator](../first-resolvent-identity-for-a-closed-operator.md), for the other points of the resolvent set
- [Defect indices count limit-circle ends](defect-indices-count-limit-circle-ends.md)
- [Weyl's criterion for the essential spectrum](../../spectrum-of-self-adjoint-operators/mem-essential-spectrum-iff-exists-singul.md) and [Compact operators send weakly null sequences to norm null sequences](../../../compact-and-fredholm/complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md)

## Related results

- [Compactness of the regular Sturm–Liouville resolvent](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/compactness-of-the-resolvent.md), for separated boundary conditions and smoother coefficients on the space of continuous functions; it does not cover the rough coefficients and the general extensions here

## Expansion

The statement and its proof are derived here; no further steps need pages. Compare it with the place in the book cited below.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.2, Theorem 9.10, (9.33), p. 228, for the case of two regular endpoints (not read; unverified).

The statement in this form and its proof are derived here.
