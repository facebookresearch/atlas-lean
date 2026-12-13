# Pechukas symmetry-conservation theorem for steepest-descent reaction paths

Along a steepest-descent path of a symmetric potential energy surface the nuclear symmetry group is constant: it can be gained only in the limit at a critical point. Both descent branches from a transition state have symmetry group $\ker\chi$, of index at most $2$ in the transition-state group.

Let $G$ be a finite group acting by orthogonal maps on $\mathbb R^m$, equipped with mass-weighted Cartesian coordinates, so that permutations of identical nuclei, rotations and reflections act orthogonally. Let $U\subset\mathbb R^m$ be open and $G$-invariant and $V\in C^2(U,\mathbb R)$ with $V(gx)=V(x)$. Steepest-descent paths are solutions of

$$\dot x(t)=-\nabla V(x(t)),$$

whose solutions in mass-weighted coordinates are the intrinsic reaction coordinate paths. For $x\in U$ let $G_x=\{g\in G:gx=x\}$.

1. (Conservation.) If $x:(t_-,t_+)\to U$ is a maximal solution, then $G_{x(t)}=G_{x(0)}$ for all $t\in(t_-,t_+)$. If $t_+=\infty$ and $x(t)\to x_\infty\in U$ as $t\to\infty$, then $x_\infty$ is a critical point and $G_{x(0)}\subseteq G_{x_\infty}$, possibly strictly.
2. (Branches from a transition state.) Let $x^*$ be a nondegenerate critical point of index $1$ and let $v$ be a unit eigenvector of the negative eigenvalue of $\nabla^2V(x^*)$. For $g\in G_{x^*}$, $gv=\chi(g)v$ with $\chi:G_{x^*}\to\{\pm1\}$ a homomorphism. The unstable set of $x^*$, consisting of $x^*$ and the solutions with $x(t)\to x^*$ as $t\to-\infty$, is near $x^*$ a $C^1$ curve tangent to $v$, and consists of $x^*$ and two trajectories (branches) $\gamma_+$ and $\gamma_-$ leaving along $+v$ and $-v$. Each $g\in G_{x^*}$ maps $\gamma_+$ onto $\gamma_{\chi(g)}$, and every point $x\ne x^*$ of either branch satisfies $G_x=\ker\chi$.

## Context

Graduate theoretical chemistry. The theorem shows that a reaction path cannot break or create symmetry except at stationary points, which is why transition-state symmetry can be read off from the reactant–product pair. Mass weighting matters: in non-mass-weighted coordinates with unequal masses, steepest descent is not the intrinsic reaction coordinate, although symmetry conservation still holds for any $G$-invariant metric.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

Part 1: $\nabla V$ is $C^1$, hence locally Lipschitz, so solutions are unique; $G$-invariance of $V$ and orthogonality give $\nabla V(gx)=g\nabla V(x)$, so $t\mapsto gx(t)$ is a solution, and $gx(0)=x(0)$ forces $gx(t)=x(t)$ for all $t$, forward and backward. The limit relation follows by continuity, and a limit of a gradient trajectory is critical. Part 2: $g\nabla^2V(x^*)g^{\mathsf T}=\nabla^2V(x^*)$ for $g\in G_{x^*}$, and the negative eigenspace is one-dimensional. The unstable manifold theorem for the $C^1$ vector field $-\nabla V$ at a hyperbolic zero gives the $C^1$ curve, which is $G_{x^*}$-invariant. $V$ is strictly decreasing along each branch, so a point of a branch is determined by its $V$-value; an element mapping a branch to itself therefore fixes it pointwise. Conversely, $g\in G_x$ for some branch point $x$ fixes the whole branch by part 1 and its limit $x^*$, and preserves the branch. Uniqueness comes from the Picard–Lindelöf theorem. A good expansion adds a page for the $C^1$ local unstable-manifold theorem for a $C^1$ vector field at a hyperbolic zero (an equilibrium whose linearization has no eigenvalue on the imaginary axis), stating that the local unstable set is a $C^1$ embedded submanifold tangent to the unstable subspace. The [local stable and unstable sets at a hyperbolic fixed point](../../../Dynamics/smooth-dynamics/stable-manifold-theorem/stable-unstable-manifolds-exist.md) page does not supply this: it concerns maps rather than flows and states only that the two local sets meet in the fixed point, not that they are $C^1$ submanifolds.

## Sources

- Philip Pechukas, *On simple saddle points of a potential surface, the conservation of nuclear symmetry along paths of steepest descent, and the symmetry of transition states*, The Journal of Chemical Physics 64 (1976) 1516–1521, <https://doi.org/10.1063/1.432370>.
