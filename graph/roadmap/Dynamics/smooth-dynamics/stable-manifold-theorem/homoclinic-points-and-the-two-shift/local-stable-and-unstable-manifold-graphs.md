# Local stable and unstable manifold graphs for a hyperbolic map

Let $f$ be a $C^1$ diffeomorphism of $\mathbb R^d$ with a hyperbolic fixed point $p$. Write $A=Df(p)$ and let $E^s$ and $E^u$ be its real invariant subspaces for eigenvalues of modulus less than and greater than one, respectively. Near $p$ the local stable and unstable manifolds are $C^1$ graphs

$$
 s(a)=p+a+h_s(a),\qquad u(b)=p+b+h_u(b),
$$

where $a$ and $b$ range over neighbourhoods of zero in $E^s$ and $E^u$, with $h_s(a)\in E^u$ and $h_u(b)\in E^s$. Both graph functions and their derivatives vanish at zero. Thus the tangent spaces at $p$ are $E^s$ and $E^u$. For a $C^k$ diffeomorphism ($k\ge1$) the graph functions are $C^k$.

The stable graph describes the points whose forward iterates stay in the local neighbourhood and converge to $p$; the unstable graph has the backward-time description. After shrinking the graphs, these iterates approach $p$ exponentially in their respective time directions. This describes local pieces, not all global returns to the neighbourhood.

## Depends on

- [Hyperbolic linear map](../is-hyperbolic-linear.md)
- [Local stable and unstable sets at a hyperbolic fixed point](../stable-unstable-manifolds-exist.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [A smooth stable graph from forward orbits alone](../a-smooth-stable-graph-from-forward-orbits.md): the forward graph construction under adapted contraction bounds.

## Expansion

- The reduction to adapted contraction bounds in local coordinates.
- The corresponding graph construction for the inverse map.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140, author’s preliminary version, §10.4, Theorems 10.5–10.6, (10.40)–(10.42), p. 288, with the iterate convention in (10.32), p. 287, and §10.2, pp. 282–283. The contracting subspace is denoted by the plus sign in §3.8, (3.204), p. 109. The credit is for the statements; the text leaves the proof to the reader.
