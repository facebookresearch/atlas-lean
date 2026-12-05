# First jet bundle and prolongation of sections

The first jet bundle $J^1 E$ of a smooth fibered manifold $\pi : E \to M$ records the value and first-order tangent map of local sections at each base point, providing the coordinate-free domain for first-order Lagrangian densities.

Let $\pi : E \to M$ be a smooth surjective submersion between finite-dimensional smooth manifolds with $\dim M = m \ge 1$ and fiber dimension $r \ge 1$. Two local smooth sections $\phi, \psi$ of $\pi$ defined on open neighborhoods of $x \in M$ are $1$-equivalent at $x$ if $\phi(x) = \psi(x)$ and their tangent maps agree at $x$: $T_x \phi = T_x \psi : T_x M \to T_{\phi(x)} E$.

The equivalence class $j^1_x \phi$ is the $1$-jet of $\phi$ at $x$, and the set of all $1$-jets is the first jet manifold

$$
J^1 E = \{ j^1_x \phi : x \in M,\; \phi \in \Gamma_{\mathrm{loc}}(E) \text{ defined near } x \},
$$

equipped with source projection $\pi_1 : J^1 E \to M$ ($j^1_x \phi \mapsto x$) and target projection $\pi_{1,0} : J^1 E \to E$ ($j^1_x \phi \mapsto \phi(x)$).

In any fibered chart $(x^\mu, u^a)$ on $E$ ($\mu = 1, \dots, m$, $a = 1, \dots, r$), the induced adapted chart on $J^1 E$ has coordinates $(x^\mu, u^a, u^a_\mu)$ defined by $u^a_\mu(j^1_x \phi) = \partial_\mu \phi^a(x)$. These charts give $J^1 E$ a smooth manifold structure of dimension $m + r + mr$ and make $\pi_{1,0} : J^1 E \to E$ an affine bundle modeled on the vector bundle $\pi^* T^* M \otimes V E$, where $V E = \ker(T\pi)$ is the vertical tangent bundle. For any smooth section $\phi : U \to E$ on an open set $U \subseteq M$, its first prolongation is the smooth section

$$
j^1 \phi : U \to J^1 E, \qquad x \mapsto j^1_x \phi.
$$

For a smooth vertical vector field $V = V^a(x, u) \partial_{u^a}$ (or a projectable vector field $X = \xi^\mu(x)\partial_{x^\mu} + \varphi^a(x, u)\partial_{u^a}$) on $E$, its first jet prolongation $\operatorname{pr}^{(1)} X$ on $J^1 E$ is the infinitesimal generator of the lifted flow on $1$-jets, given in adapted coordinates by

$$
\operatorname{pr}^{(1)} X = \xi^\mu \frac{\partial}{\partial x^\mu} + \varphi^a \frac{\partial}{\partial u^a} + \left( \frac{d \varphi^a}{dx^\mu} - u^a_\nu \frac{\partial \xi^\nu}{\partial x^\mu} \right) \frac{\partial}{\partial u^a_\mu},
$$

where the total derivative operator on smooth functions of $(x, u)$ is

$$
\frac{d}{dx^\mu} = \frac{\partial}{\partial x^\mu} + u^b_\mu \frac{\partial}{\partial u^b}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- D. J. Saunders, *The Geometry of Jet Bundles*, London Mathematical Society Lecture Note Series 142, Cambridge University Press, 1989. https://doi.org/10.1017/CBO9780511526411, Chapter 4, §§4.1–4.4 (first jet bundle $J^1\pi$, affine bundle structure, and prolongations).
- P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts in Mathematics 107, Springer, 1993. https://doi.org/10.1007/978-1-4612-4350-2, Chapter 2, §2.3, Theorem 2.36 (prolongation of group actions and vector fields).
