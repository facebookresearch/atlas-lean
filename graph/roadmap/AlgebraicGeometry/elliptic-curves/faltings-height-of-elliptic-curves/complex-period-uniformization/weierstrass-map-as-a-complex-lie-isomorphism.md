# The Weierstrass map as an isomorphism of complex Lie groups

Let $L$ be a period pair with lattice $\Lambda$ and Weierstrass function $\wp_L$. Give the elliptic curve $E_\Lambda:Y^2=4X^3-g_2(\Lambda)X-g_3(\Lambda)$ its complex analytic structure and its group law with origin $O=[0:1:0]$. The map

$$
\Phi_\Lambda:\mathbb C/\Lambda\longrightarrow E_\Lambda(\mathbb C),\qquad
[z]\longmapsto\begin{cases}
[\wp_L(z):\wp'_L(z):1] & z\notin\Lambda,\\
O & z\in\Lambda
\end{cases}
$$

is an isomorphism of complex Lie groups: it is additive and bijective, and both it and its inverse are holomorphic.

## Depends on

- [The lattice spanned by a complex period pair](lattice-of-a-complex-period-pair.md)
- [The Weierstrass function of a period pair](weierstrass-function-of-a-period-pair.md)
- [The j-invariant of the elliptic curve of a lattice](j-invariant-of-the-lattice-cubic.md)
- [The Weierstrass parametrization on the complex torus](../../../../Analysis/special-functions/elliptic-functions/the-weierstrass-parametrization-is-a-bijection/weierstrass-param-quot.md)

## Proof depends on

- [Differential equation of the Weierstrass function](differential-equation-of-the-weierstrass-function.md)
- [Evenness of the Weierstrass function](evenness-of-the-weierstrass-function.md)
- [Lattice periods of the Weierstrass function](lattice-periods-of-the-weierstrass-function.md)
- [The Weierstrass function has degree two on the complex torus](degree-two-of-the-weierstrass-function.md)
- [The Weierstrass parametrization is a bijection](../../../../Analysis/special-functions/elliptic-functions/the-weierstrass-parametrization-is-a-bijection/bijective-weierstrass-param-quot.md)
- [The quotient projection is locally biholomorphic](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/complex-tori-as-complex-manifolds/is-local-diffeomorph-mk.md)
- [The Weierstrass parametrization is locally biholomorphic in the charts of $E_L$](../../../../Analysis/special-functions/elliptic-functions/the-weierstrass-parametrization-is-locally-bihol/is-local-diffeomorph-at-chart.md)
- [The addition theorem for the Weierstrass function](../../../../Analysis/special-functions/elliptic-functions/addition-theorem-for-the-weierstrass-function.md)
- [The Weierstrass parametrization is a group isomorphism](../../../../Analysis/special-functions/elliptic-functions/weierstrass-parametrization-is-a-group-isomorphism.md)

## Expansion

Construct the complex manifold structure on the projective cubic and identify its charts with the local coordinates $X$, $Y$ and $X/Y$ used by the local biholomorphism result. Descend through the quotient charts and compare the group law in coordinates $y=Y/2$.

## Sources

- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf#page=100), 2nd ed., World Scientific, 2021, author’s version, Chapter III, Proposition 3.7, p. 95, and Corollary 3.9, p. 96, for the analytic and group statements respectively.
- A. V. Sutherland, [*18.783 Elliptic Curves*, Lecture 15](https://math.mit.edu/classes/18.783/2025/LectureNotes15.pdf#page=1), MIT, Fall 2025, §15, p. 1, including the value at the origin and the complex Lie group statement.
