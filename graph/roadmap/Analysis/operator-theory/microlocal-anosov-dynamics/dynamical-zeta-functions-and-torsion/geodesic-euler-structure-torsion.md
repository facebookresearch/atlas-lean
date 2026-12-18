# Torsion of the unit tangent bundle with nontrivial fibre action

Let $X$ be a compact oriented hyperbolic orbisurface of genus $g$ with $r$ cone
points of orders $\nu_1,\dots,\nu_r$ and $2g-2+r>0$. Use the presentation (1.1)
of Bénard, Frahm and Spilioti for $\pi_1(X_1)$, where $X_1$ is the unit tangent bundle.
The regular fibre generator is $u=\widetilde k_\pi$: lift the path of matrices
$k_\theta=\left(\begin{smallmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{smallmatrix}\right)$
modulo $\{\pm I\}$ from the identity for $0\le\theta\le\pi$. With the handle generators
$a_i,b_i$ and lifts $c_j$ of the boundary loops around the cone points, $u$ is central and

$$
\prod_{i=1}^g[a_i,b_i]\prod_{j=1}^r c_j=u^{2g-2+r},\qquad c_j^{\nu_j}=u.
$$

Let $\rho:\pi_1(X_1)\to\mathrm{GL}_n(\mathbb C)$ be irreducible with $\rho(u)\ne I_n$.

The twisted homology of $X_1$ vanishes. For every hyperbolic metric on $X$, take the
Euler structure $e_{\mathrm{geod}}$ given by the geodesic vector field and the natural
homology orientation $\omega_1$: follow a basis in degrees zero and one by the dual
basis in degrees two and three, over $\mathbb R$. Normalize the sign-refined
Reidemeister–Turaev torsion as Bénard, Frahm and Spilioti do. On an oriented circle
use the natural Euler structure $e^\circ$: lift the single vertex arbitrarily and take
the lifted oriented edge starting there. For generator $w$ acting by $H$ with
$\det(H-I_n)\ne0$, this gives $\pm\det(H-I_n)^{-1}$. Translating only the edge
by $w^m$, $m\in\mathbb Z$, multiplies this value by $\det(H)^m$.
This is the reciprocal of Fried's normalization. Then the torsion is

$$
\operatorname{tor}(X_1,\rho,e_{\mathrm{geod}},\omega_1)=
\frac{\det(I_n-\rho(u))^{2g+r-2}}{\prod_{j=1}^r\det(I_n-\rho(c_j))}.
$$

For a surface without cone points the denominator is the empty product $1$.

## Depends on

- [Signature of a cofinite Fuchsian group](../../../../Geometry/geometric-group-theory/lattices-and-rigidity/paradoxicality-and-fuchsian-kleinian/fuchsian-group-signature.md)

## Expansion

Separate the cellular torsion convention and homology orientation, the decomposition
along tori, the comparison of lifts with the geodesic Euler structure and the sign
calculation in §§2.3.1–2.3.3.

## Sources

- L. Bénard, J. Frahm and P. Spilioti, [*The twisted Ruelle zeta function on compact hyperbolic orbisurfaces and Reidemeister–Turaev torsion*](https://www.numdam.org/item/10.5802/jep.247.pdf), J. Éc. polytech. Math. 10 (2023), §2.1.2, p. 1401, Remark 2.1.3, p. 1402, Example 2.2.2, p. 1403, §2.2, Theorem 2.3.1, p. 1408, and §2.3.3, p. 1414; for the loops see §§1.1–1.2, pp. 1397–1398, especially (1.1).
