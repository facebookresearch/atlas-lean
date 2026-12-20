# Acyclicity detected by the circle fibre

Let $\Sigma$ be a closed connected oriented Riemannian surface of negative curvature and
genus $g\ge2$. On its unit tangent bundle $N=S\Sigma$, let $F$ be a complex flat bundle
of rank $r$ with holonomy $\rho:\pi_1(N)\to\mathrm{GL}_r(\mathbb C)$. Let $u$ be a
generator of the fibre subgroup $\mathbb Z\subset\pi_1(N)$ and put $A=\rho(u)$.
Then $H^q(N;F)=0$ for every $q$ if and only if $1$ is not an eigenvalue of $A$.
In that case, in Shen's determinant convention,

$$
T_F(N)=|\det A|^{1-g}|\det(I-A)|^{2(g-1)},\qquad
T_F(N)=\prod_{q=1}^3 (\det{}'\Delta_{q,F})^{(-1)^q q/2}.
$$

The prime denotes zeta regularization with the kernel omitted. Here $\Delta_{q,F}$
is the Hodge Laplacian on $F$-valued $q$-forms for a Riemannian metric on $N$ and
a Hermitian metric on $F$; the holonomy need not preserve the metric.

## Depends on

- [Unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [De Rham complex and cohomology over the reals](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Cohomology with local coefficients](../../../../Topology/algebraic-topology/homology-cohomology/cohomology-with-local-coefficients.md)

## Proof depends on

- [Twisted cohomology of the unit tangent circle fibration](twisted-circle-leray.md), in particular the surviving term $E_2^{1,0}=H^1(\Sigma;\ker(A-I))$.
- [The fibration formula for analytic torsion](analytic-torsion-fibration.md) with acyclic circle fibres.
- [Global Gauss–Bonnet theorem](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/global-gauss-bonnet-theorem.md)

## Expansion

For the converse, isolate the nonvanishing of $H^1(\Sigma;\ker(A-I))$ when the
invariant system has positive rank, using its negative Euler characteristic.
No isomorphism of the twisted transgression is required. For the torsion value,
separate the circle calculation from Theorem 1.9 and keep the determinant of
the fibre holonomy in the nonunitary case.

## Sources

- S. Shen, [*Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*](https://webusers.imj-prg.fr/~shu.shen/publication/SurveyFried.pdf), Progress in Mathematics 338 (2021), §§1.1–1.3, Definitions 1.3–1.4, Theorem 1.6, Example 1.7 and Theorems 1.8–1.9, pp. 252–255; Corollary 5.4, pp. 269–270, especially (5.8)–(5.11) and (5.14).
