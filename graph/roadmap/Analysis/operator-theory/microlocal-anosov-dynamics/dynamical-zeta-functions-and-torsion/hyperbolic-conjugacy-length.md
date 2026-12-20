# Closed geodesic lengths from hyperbolic conjugacy classes

Let $G=\mathrm{SO}_0(d,1)$ for odd $d\ge3$, $K=\mathrm{SO}(d)$ and $Y=\Gamma\backslash G/K$ with $\Gamma$ discrete, torsion-free and cocompact. Use the [Cartan and restricted-root data](hyperbolic-cartan-root-data.md), in particular the metric given by $B$, the abelian line $\mathfrak b$ and its compact centralizer $M$.

Each nonidentity conjugacy class $[\gamma]$ in $\Gamma$ gives a free homotopy class of loops in $Y$, with orientation retained. Its closed geodesics, taken at constant speed on $\mathbb R/\mathbb Z$, have length

$$
\ell_{[\gamma]}=\min_{x\in G/K}d_{G/K}(x,\gamma x)=\sqrt{B(a,a)},
$$

where $d_{G/K}$ is the Riemannian distance and $\gamma$ is conjugate in $G$ to $\exp(a)k^{-1}$ with $0\ne a\in\mathfrak b$ and $k\in M$. Such a representative exists. The length counts the entire traversal. The multiplicity $m_{[\gamma]}$ counts repetitions of the primitive orbit, equivalently the order of the kernel of the circle action by parameter shifts on the family of closed geodesics in the class.

## Depends on

- [Cartan and restricted-root data](hyperbolic-cartan-root-data.md)
- [Geodesic flow on the unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md)
- [Free homotopy classes and the length of a traversal](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/shortest-geodesics-in-a-free-homotopy-class.md)

## Expansion

Separate the semisimple representative, the identification of closed geodesics with the centralizer quotient of the minimum set, and the translation length and multiplicity formulas.

## Sources

- S. Shen, [*Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*](https://webusers.imj-prg.fr/~shu.shen/publication/SurveyFried.pdf), Progress in Mathematics 338 (2021), (2.16), p. 258, §5.2, (5.15)–(5.21), pp. 270–271, §5.4.4 and Proposition 5.8, (5.42), pp. 274–275, and §5.7, paragraph before (5.86), p. 281.
