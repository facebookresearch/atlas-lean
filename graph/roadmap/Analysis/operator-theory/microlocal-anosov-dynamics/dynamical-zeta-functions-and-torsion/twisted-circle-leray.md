# Twisted cohomology of the unit tangent circle fibration

Let $\pi:N=S\Sigma\to\Sigma$ be the unit tangent circle bundle of a connected closed oriented negatively curved Riemannian surface. Let $F$ be a finite-rank flat complex vector bundle on $N$, not necessarily unitary. Write $H^*(\cdot;F)$ for cohomology with the associated local coefficients. The fibre cohomology systems $\mathcal H^q$ on $\Sigma$ have fibres $H^q(\pi^{-1}(x);F|_{\pi^{-1}(x)})$ at $x\in\Sigma$.

There is a cohomological Leray spectral sequence

$$
E_2^{p,q}=H^p(\Sigma;\mathcal H^q)\quad\Longrightarrow\quad H^{p+q}(N;F),
\qquad d_j:E_j^{p,q}\longrightarrow E_j^{p+j,q-j+1}.
$$

Only $0\le p\le2$ and $q=0,1$ can contribute. Starting at $E_2$, the only possible nonzero differential is $d_2:E_2^{0,1}\to E_2^{2,0}$. For a fibre generator acting by $A$, the degree-zero fibre system consists of the invariant vectors $\ker(A-I)$, where $I$ is the identity on the coefficient space.

## Depends on

- [Unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Local systems and transport](../../../../Topology/algebraic-topology/homology-cohomology/local-coefficients.md)
- [Cohomology with local coefficients](../../../../Topology/algebraic-topology/homology-cohomology/cohomology-with-local-coefficients.md)
- [Convergence and the associated graded groups](../../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md)

## Expansion

Construct the filtration with coefficients on the total space. Identify transport on the circle cohomology, including the degree-one quotient by $A-I$, and compare the local-system and flat de Rham descriptions. The [constant-coefficient Serre sequence](../../../../Topology/algebraic-topology/spectral-sequences/cohomological-serre-spectral-sequence.md) alone does not specify the twist on the total space.

## Sources

- S. Shen, [*Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*](https://webusers.imj-prg.fr/~shu.shen/publication/SurveyFried.pdf), Progress in Mathematics 338 (2021), §1.1, p. 252, §1.3, p. 254, and the proof of Corollary 5.4, (5.8) and (5.10)–(5.11), p. 269.
