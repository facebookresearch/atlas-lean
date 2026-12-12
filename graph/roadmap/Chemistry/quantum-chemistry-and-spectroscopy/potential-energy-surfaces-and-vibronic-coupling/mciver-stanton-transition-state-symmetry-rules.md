# McIver–Stanton symmetry rules for chemical transition states

At a transition state of a symmetric potential energy surface the transition vector spans a one-dimensional real representation of the transition-state symmetry group: it is symmetric under operations preserving reactant and product and antisymmetric under operations exchanging them, never degenerate.

Let $G$ be a finite group acting orthogonally on mass-weighted nuclear coordinates in $\mathbb R^m$ (rotations, reflections and permutations of identical nuclei), $U\subset\mathbb R^m$ open and $G$-invariant, and $V\in C^2(U,\mathbb R)$ with $V(gx)=V(x)$. Let $x^*$ be a transition state, a nondegenerate critical point of index $1$, with stabilizer $G_{x^*}$, and let the transition vector $v$ be a unit eigenvector of the unique negative eigenvalue of $\nabla^2V(x^*)$. Let $\gamma_\pm$ be the two steepest-descent branches ($\dot x=-\nabla V(x)$) leaving $x^*$ along $\pm v$, and assume each converges to a critical point $x_\pm$ (reactant and product minima). Then:

1. $gv=\chi(g)v$ for $g\in G_{x^*}$, where $\chi:G_{x^*}\to\{\pm1\}$ is a homomorphism; so $v$ spans a real one-dimensional representation and never belongs to a degenerate irreducible representation of $G_{x^*}$.
2. $\chi(g)=1$ iff $g$ maps each branch to itself, and then $g$ fixes both branches pointwise and $g\in G_{x_+}\cap G_{x_-}$; $\chi(g)=-1$ iff $g$ exchanges the branches, and then $gx_+=x_-$.
3. Consequently $\ker\chi\subseteq G_{x_+}\cap G_{x_-}$ and $[G_{x^*}:\ker\chi]\le2$. Assume moreover $x_+\ne x_-$. Then $\chi$ is nontrivial if and only if some $g\in G_{x^*}$ satisfies $gx_+=x_-$, in which case the reaction is an identity reaction and $[G_{x^*}:\ker\chi]=2$; otherwise (in particular if reactant and product are not symmetry-equivalent) $G_{x^*}=\ker\chi\subseteq G_{x_+}\cap G_{x_-}$. The hypothesis $x_+\ne x_-$ cannot be dropped: on a tilted Mexican-hat surface with trivial symmetry group, both branches from the saddle on the rim descend to the same minimum, so the identity maps $x_+$ to $x_-$ while $\chi$ is trivial.

Corollary: a critical point at which the Hessian's negative eigenspace carries a degenerate irreducible representation of the stabilizer cannot be a transition state; if its only negative eigenvalues come from such a representation, it has index at least $2$.

## Context

Graduate theoretical chemistry. These rules constrain the geometry of transition states before any calculation: for example, a transition state for a reaction between non-equivalent minima cannot have higher symmetry than the common symmetry of reactant and product, and a degenerate imaginary-frequency mode signals a higher-order saddle.

## Depends on

- [Murrell–Laidler index-1 theorem for chemical transition states](murrell-laidler-transition-state-index-theorem.md)

## Proof depends on

- [Pechukas symmetry-conservation theorem for steepest-descent reaction paths](pechukas-reaction-path-symmetry-conservation.md)

## Expansion

For $g\in G_{x^*}$, $G$-invariance and orthogonality give $g\nabla^2V(x^*)g^{\mathsf T}=\nabla^2V(x^*)$, so $g$ preserves the one-dimensional negative eigenspace, giving $\chi$. By the Pechukas theorem $g$ maps the unstable curve of $x^*$ to itself, sending the branch tangent to $v$ to the branch tangent to $\chi(g)v$, and a branch-preserving element fixes the branch pointwise because $V$ is strictly decreasing along it; passing to limits gives $gx_\pm=x_\pm$ or $gx_+=x_-$. Part 3: if $x_+\ne x_-$ and $gx_+=x_-$, then $\chi(g)=1$ would force $gx_+=x_+$, so $\chi(g)=-1$; the converse is part 2. The corollary uses that a degenerate irreducible representation contributes at least two negative eigenvalues, while an index-$1$ point has one. Needed: equivariance of Hessians, the steepest-descent branches of an index-$1$ saddle and their symmetry, and the definition of transition state as a nondegenerate index-$1$ critical point.

## Sources

- Richard E. Stanton and James W. McIver, *Group theoretical selection rules for the transition states of chemical reactions*, Journal of the American Chemical Society 97 (1975) 3632–3646, <https://doi.org/10.1021/ja00846a012>.
