# Covering Dirichlet-to-Neumann maps of interior conductivity perturbations

Let $d\ge 2$ be an integer, $B=B(0,1)\subset\mathbb R^d$ and $S=\partial B$. Let $\mathcal A$ consist of the real conductivities $\gamma\in C^\infty(\overline B)$ with $1/2\le\gamma\le 2$ and $\gamma=1$ on $\overline B\setminus B(0,1/2)$.

Write $\Lambda_\gamma$ for the weak Dirichlet-to-Neumann map of $\nabla\cdot(\gamma\nabla u)=0$ on $B$ and $\Lambda_1$ for the map of the constant conductivity $1$. Equip

$$
Y=\mathcal B\bigl(H^{1/2}(S),H^{-1/2}(S)\bigr)
$$

with the operator norm for the spectral Sobolev norms on the sphere.

There is a constant $C>0$ depending only on $d$ such that for every $0<\eta<e^{-1}$ there is a finite set $N_\eta\subset Y$ satisfying

$$
|N_\eta|\le \exp\!\bigl(C(\log(1/\eta))^{2d-1}\bigr),
$$

$$
\forall\gamma\in\mathcal A\quad\exists T\in N_\eta\quad
\|(\Lambda_\gamma-\Lambda_1)-T\|_Y\le\eta.
$$

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Half-order Sobolev norms in a spherical harmonic basis](spherical-harmonic-half-order-norms.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](dtn-map-symmetry-and-monotonicity.md)
- [Alessandrini's identity for conductivity Dirichlet-to-Neumann maps](alessandrini-identity.md)
- [Spherical harmonics on the round sphere](../../../../harmonic-analysis/spherical-harmonics/README.md)
- [Half-order Sobolev norms in a spherical harmonic basis](spherical-harmonic-half-order-norms.md)
- [Volumetric covering bound for Euclidean balls](../../../../banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)

## Sources

- M. Di Cristo and L. Rondi, [*Examples of exponential instability for elliptic inverse problems*](https://arxiv.org/pdf/math/0303126v1#page=18), arXiv:math/0303126v1 (2003), Theorem 3.1(ii) and Lemma 3.2, pp. 18–20, for the operator covering estimate with counting exponent $p=d-1$; Example 4.3, p. 22, for spherical harmonic multiplicities and interior decay. The application in §5.1, (5.2)–(5.4), pp. 25–26, treats an inclusion of constant contrast rather than the full class $\mathcal A$.
- H. Koch, A. Rüland and M. Salo, [*On instability mechanisms for inverse problems*](https://arxiv.org/pdf/2012.01855v3#page=29), Ars Inveniendi Analytica (2021), Paper No. 7, §2.4, pp. 14–15, for the Sobolev norms and Theorem 3.16(b), pp. 28–29, for the entropy bound for smoothing operators and their adjoints.
