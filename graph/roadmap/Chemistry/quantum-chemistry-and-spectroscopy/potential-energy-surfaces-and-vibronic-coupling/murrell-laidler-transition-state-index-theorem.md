# Murrell–Laidler index-1 theorem for chemical transition states

The highest point of a minimax reaction path between two minima, if it is a nondegenerate critical point attained only once on the path, has Hessian index exactly $1$. Saddles of index $\ge2$ can be bypassed by strictly lower paths, so they are never transition states.

Let $U\subset\mathbb R^m$ be open and path-connected and $V\in C^\infty(U,\mathbb R)$ (a smooth potential energy surface in internal coordinates). A critical point $x^*$ ($\nabla V(x^*)=0$) is nondegenerate if the Hessian $\nabla^2V(x^*)$ is invertible; its index is the number of negative eigenvalues of $\nabla^2V(x^*)$, counted with multiplicity. The index is unchanged by any invertible linear change of coordinates, in particular by passing to mass-weighted coordinates (Sylvester's law of inertia). For $A,B\in U$ let $\Gamma_{AB}$ be the set of continuous paths $\gamma:[0,1]\to U$ from $A$ to $B$, and

$$c=\inf_{\gamma\in\Gamma_{AB}}\ \max_{t\in[0,1]}V(\gamma(t)).$$

1. (Local sublevel sets.) If $x^*$ is a nondegenerate critical point of index $k$ with $V(x^*)=c^*$, then for every sufficiently small $r>0$ the set $N_r=\{x:|x-x^*|<r,\ V(x)<c^*\}$ is empty if $k=0$, has exactly two path components if $k=1$, and is nonempty and path-connected if $k\ge2$.
2. (Index-1 theorem.) Suppose $V(A)<c$ and $V(B)<c$, and $\gamma\in\Gamma_{AB}$ is a minimax path, $\max_tV(\gamma(t))=c$, on which the value $c$ is attained at exactly one parameter $t^*$, where $x^*=\gamma(t^*)$ is a nondegenerate critical point. Then $x^*$ has index exactly $1$.

## Context

Graduate physical chemistry; the precise form of the chemists' definition of a transition state as a first-order saddle point. Both hypotheses of part 2 matter: if the top of a path is not a critical point the path can be lowered, and a degenerate critical point at the top need not have index $1$ (a monkey saddle, $x_1^3-3x_1x_2^2$, has index $0$). In chemistry $V$ is a [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md), but the theorem uses only that $V$ is smooth.

## Depends on

None.

## Proof depends on

- [Morse lemma](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/morse-theory/morse-lemma.md)

## Proof sketch

Part 1: multiplying $x\mapsto V(x^*+x)-c^*$ by a smooth cutoff equal to $1$ near $0$ gives a smooth function on $\mathbb R^m$ to which the Morse lemma applies; it yields a local diffeomorphism $\varphi$ with $\varphi(0)=0$ and $V(x^*+x)=c^*+Q_k(\varphi(x))$ near $0$, where $Q_k(y)=-y_1^2-\dots-y_k^2+y_{k+1}^2+\dots+y_m^2$ and $k$ is the index, since $Q_k$ and the Hessian are congruent. For small $r$ the image $\varphi(B_r(0))$ is star-shaped about $0$, because $s\mapsto|\varphi^{-1}(su)|$ is strictly increasing for small $s>0$, uniformly in the unit vector $u$. The cone $C_k=\{Q_k<0\}$ is invariant under positive scaling, so every point of $\varphi(B_r(0))\cap C_k$ is joined along its ray to a small ball $B_\varepsilon(0)\subseteq\varphi(B_r(0))$, and the components of $N_r$ correspond to those of $B_\varepsilon(0)\cap C_k$: none for $k=0$, the two halves $y_1>0$ and $y_1<0$ for $k=1$, and one for $k\ge2$, since then $\{y\in\mathbb R^k:0<|y|<\varepsilon\}$ is connected. Part 2: index $0$ is impossible since $V(\gamma(t))<c$ for $t\ne t^*$ arbitrarily close to $t^*$. If the index were at least $2$, choose $t_1<t^*<t_2$ with $\gamma(t_1),\gamma(t_2)\in N_r$, join them inside $N_r$, on which $V<c$, and keep $\gamma$ elsewhere, where $V<c$ by compactness; the new path has maximum strictly below $c$, contradicting the definition of $c$.

## Sources

- J. N. Murrell and K. J. Laidler, *Symmetries of activated complexes*, Transactions of the Faraday Society 64 (1968) 371–377, <https://doi.org/10.1039/tf9686400371>.
- J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963, Part I, §2, Lemma 2.2 (the Morse lemma), <https://doi.org/10.1515/9781400881802>.
