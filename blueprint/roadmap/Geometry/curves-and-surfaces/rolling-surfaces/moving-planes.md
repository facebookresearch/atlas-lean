# Following tangent planes along a surface and its Gauss image

Translate all tangent vectors into one copy of Euclidean three-space. Two paths on different surfaces can then have the same tangent plane at each time, even if they have different positions and velocities. A tangent vector carried without twisting sees the moving plane, not its point of attachment. In this comparison the identification is translation, not the differential of a map between the surfaces.

## Expansion

- Let $x_i:[a,b]\to S_i$ be smooth paths on smooth embedded surfaces in $\mathbb R^3$. Suppose their translated tangent planes are the same linear subspace $E(t)$ at each corresponding time. A smooth field $v(t)\in E(t)$ is parallel on one path exactly when it is parallel on the other: both tests are $\dot v(t)\perp E(t)$. With equal initial vectors their transported vectors agree at every time. In the contact motion with $A(t)=1$ the two rotation defects vanish, but no slip would also require $\dot x_1=\dot x_2$. Equality of just the two endpoint planes is not the hypothesis.
- Suppose two smooth surfaces without boundary share a smooth arc, and near every point of the arc the second stays in one closed side of the first (as when the first is a smooth region boundary supporting the second). At every point of the arc a local defining function for the first has a one-sided extremum on the second. Their tangent planes there coincide, so their transports along that arc agree without any prior choice of matching orientations.
- Along a smooth surface path $x$, choose a smooth unit normal $n(t)$. The path $n$ on the round unit sphere has translated tangent plane $n(t)^\perp=T_{x(t)}S$. Transport along $x$ and along $n$ therefore gives the same map between the endpoint planes, even if $n$ is stationary or retraces an arc. No invertible Gauss differential is needed. For closed $x$ and a closing choice $n(a)=n(b)$ this also identifies the two return maps; neither need be the identity.
- For a smooth path on $[a,b]$, project successively onto $E(t_1),\ldots,E(t_k)$ along a partition $a=t_0<\cdots<t_k=b$, starting in $E(a)$. The products converge to tangent transport as the largest step tends to zero. Indeed, for a smooth parallel field $v$, projecting $v(s)$ onto $E(t)$ differs from $v(t)$ by $O((t-s)^2)$ since $v'(t)\perp E(t)$; the projections are contractions, so these errors sum to $O((b-a)\max_j(t_j-t_{j-1}))$.

## Depends on

- [The tangent rotation test for a contact motion](rotation-tests.md)

## Proof depends on

- [Existence and uniqueness for a globally Lipschitz ODE](../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md): in a tangent frame the parallel equation has bounded linear coefficients on compact subintervals. Uniqueness for each initial vector turns the common field equation into equality of transports.
- [A local defining function for a hypersurface](../curvature-of-hypersurfaces/is-local-defining-function.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§16A–B, pp. 134–136, Observation 16.3 and Exercise 16.4 (hint p. 202); §16C, pp. 136–137 (successive projections and Exercise 16.5; octant-loop hint p. 202); §17D, p. 144 (comparison with the spherical normal path).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.2, p. 320, immediately before Proposition 8.8: the equality of the two translated tangent spaces. This identification is the input, not a formula involving the derivative of the Gauss map.
