# McIver–Stanton symmetry rules for chemical transition states

A symmetry of a transition state that fixes the transition vector fixes both the reactant and the product, and one that reverses it exchanges them. Hence a transition state between minima that are not symmetry-equivalent has no symmetry beyond what reactant and product share.

Use the setting of [Pechukas's symmetry-conservation theorem](pechukas-reaction-path-symmetry-conservation.md): a finite group $G$ acting orthogonally on mass-weighted nuclear coordinates in $\mathbb R^m$, an open $G$-invariant set $U\subseteq\mathbb R^m$, a $G$-invariant potential $V\in C^2(U,\mathbb R)$, stabilizers $G_x=\{g\in G:gx=x\}$, a transition state $x^*$ (a nondegenerate critical point of index $1$), the homomorphism $\chi:G_{x^*}\to\{\pm1\}$ with $gv=\chi(g)v$ for a unit vector $v$ spanning the negative eigenspace of $\nabla^2V(x^*)$, and the steepest-descent branches $\gamma_+$, $\gamma_-$ leaving $x^*$ along $+v$ and $-v$. Part 2 of that theorem, that $v$ spans a one-dimensional real representation of $G_{x^*}$ and each $g\in G_{x^*}$ maps $\gamma_+$ onto $\gamma_{\chi(g)}$, contains the original rules of Stanton and McIver. Assume moreover that each branch, parametrized as a solution of $\dot x=-\nabla V(x)$, converges as $t\to\infty$ to a point $x_\pm\in U$ (the reactant and product minima). Then:

1. (Endpoints.) If $g\in G_{x^*}$ and $\chi(g)=1$, then $g\in G_{x_+}\cap G_{x_-}$. If $\chi(g)=-1$, then $gx_+=x_-$ and $gx_-=x_+$. In particular $\ker\chi\subseteq G_{x_+}\cap G_{x_-}$, and $\ker\chi$ has index at most $2$ in $G_{x^*}$.
2. (Identity reactions.) Assume $x_+\ne x_-$. Then $\chi$ is nontrivial if and only if $gx_+=x_-$ for some $g\in G_{x^*}$; in that case the reaction is an identity reaction, with reactant and product related by a symmetry of the transition state, and $\ker\chi$ has index exactly $2$ in $G_{x^*}$. Otherwise, in particular whenever reactant and product are not related by any element of $G_{x^*}$, $G_{x^*}=\ker\chi\subseteq G_{x_+}\cap G_{x_-}$. The hypothesis $x_+\ne x_-$ cannot be dropped: on a tilted Mexican-hat surface with trivial symmetry group, both branches from the saddle on the rim descend to the same minimum, so the identity maps $x_+$ to $x_-$ while $\chi$ is trivial.

Corollary: let $y\in U$ be a nondegenerate critical point of $V$ and suppose the negative eigenspace of $\nabla^2V(y)$ contains a nonzero $G_y$-invariant subspace on which $G_y$ acts irreducibly with dimension at least $2$. Then $y$ has index at least $2$, so it is not a transition state.

## Context

Graduate theoretical chemistry. These rules constrain the geometry of transition states before any calculation: for example, a transition state for a reaction between non-equivalent minima cannot have higher symmetry than the common symmetry of reactant and product, and a degenerate imaginary-frequency mode signals a higher-order saddle.

## Depends on

- [Pechukas symmetry-conservation theorem for steepest-descent reaction paths](pechukas-reaction-path-symmetry-conservation.md)

## Proof depends on

None.

## Proof sketch

Part 1: for $g\in G_{x^*}$, $G$-invariance of $V$ and orthogonality of $g$ make $t\mapsto g\gamma_+(t)$ a solution of $\dot x=-\nabla V(x)$; by Pechukas's theorem its image is $\gamma_{\chi(g)}$, so it is a time translate of $\gamma_{\chi(g)}$, and letting $t\to\infty$ gives $gx_+=x_{\chi(g)}$. The same argument with $-v$ in place of $v$ gives $gx_-=x_{-\chi(g)}$. The kernel of a homomorphism onto a subgroup of $\{\pm1\}$ has index at most $2$. Part 2: if $x_+\ne x_-$ and $gx_+=x_-$, then $\chi(g)=1$ would give $gx_+=x_+\ne x_-$, so $\chi(g)=-1$; conversely $\chi(g)=-1$ gives $gx_+=x_-$ by part 1. If no such $g$ exists, $\chi$ is trivial and part 1 gives the inclusion. Corollary: the index of $y$ is the dimension of the negative eigenspace, which contains a subspace of dimension at least $2$.

## Sources

- Richard E. Stanton and James W. McIver, *Group theoretical selection rules for the transition states of chemical reactions*, Journal of the American Chemical Society 97 (1975) 3632–3646, <https://doi.org/10.1021/ja00846a012>.
- Philip Pechukas, *On simple saddle points of a potential surface, the conservation of nuclear symmetry along paths of steepest descent, and the symmetry of transition states*, The Journal of Chemical Physics 64 (1976) 1516–1521, <https://doi.org/10.1063/1.432370>; its abstract states the restriction of transition-state symmetry to the joint symmetry of reactant and product, with the exception of reactions between symmetry-related reactant and product.
