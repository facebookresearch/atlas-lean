# Murrell–Laidler index-1 theorem for chemical transition states

The highest point of a minimax reaction path between two minima, if it is a nondegenerate critical point attained only once on the path, has Hessian index exactly $1$. Saddles of index $\ge2$ can be bypassed by strictly lower paths, so they are never transition states.

Let $U\subset\mathbb R^m$ be open and path-connected and $V\in C^2(U,\mathbb R)$ (a potential energy surface in internal coordinates). A critical point $x^*$ ($\nabla V(x^*)=0$) is nondegenerate if the Hessian $\nabla^2V(x^*)$ is invertible; its index is the number of negative eigenvalues of $\nabla^2V(x^*)$, counted with multiplicity. The index is unchanged by any invertible linear change of coordinates, in particular by passing to mass-weighted coordinates (Sylvester's law of inertia). For $A,B\in U$ let $\Gamma_{AB}$ be the set of continuous paths $\gamma:[0,1]\to U$ from $A$ to $B$, and

$$c=\inf_{\gamma\in\Gamma_{AB}}\ \max_{t\in[0,1]}V(\gamma(t)).$$

1. (Local sublevel sets.) If $x^*$ is a nondegenerate critical point of index $k$ with $V(x^*)=c^*$, then for every sufficiently small $r>0$ the set $N_r=\{x:|x-x^*|<r,\ V(x)<c^*\}$ is empty if $k=0$, has exactly two path components if $k=1$, and is nonempty and path-connected if $k\ge2$.
2. (Index-1 theorem.) Suppose $V(A)<c$ and $V(B)<c$, and $\gamma\in\Gamma_{AB}$ is a minimax path, $\max_tV(\gamma(t))=c$, on which the value $c$ is attained at exactly one parameter $t^*$, where $x^*=\gamma(t^*)$ is a nondegenerate critical point. Then $x^*$ has index exactly $1$.

## Context

Graduate physical chemistry; the precise form of the chemists' definition of a transition state as a first-order saddle point. Both hypotheses of part 2 matter: if the top of a path is not a critical point the path can be lowered, and a degenerate critical point at the top need not have index $1$ (a monkey saddle, $x_1^3-3x_1x_2^2$, has index $0$).

## Depends on

- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

None.

## Expansion

Part 1: by the Morse lemma (in its topological form, available for $C^2$ functions with a nondegenerate critical point), $V$ is locally conjugate to $c^*-|y|^2+|z|^2$ with $y\in\mathbb R^k$, $z\in\mathbb R^{m-k}$; in a Morse-chart neighborhood $\{|y|<\varepsilon,|z|<\varepsilon\}$ the sublevel set $\{|z|<|y|\}$ is empty for $k=0$, has exactly two path components $y_1\gtrless0$ for $k=1$, and is path-connected for $k\ge2$ because $\mathbb R^k\setminus\{0\}$ is connected. Small round balls about $x^*$ and Morse-chart neighborhoods are cofinal with each other, and the sublevel set in each is a deformation of the cone structure, so the same component counts hold for $N_r$ with $r$ small. Part 2: index $0$ is impossible since $V(\gamma(t))<c$ for $t\ne t^*$ arbitrarily close to $x^*$. If the index were at least $2$, choose $t_1<t^*<t_2$ with $\gamma(t_1),\gamma(t_2)\in N_r$, join them inside $N_r$ (on which $V<c$), and keep $\gamma$ elsewhere, where $V<c$ by compactness; the new path has maximum strictly below $c$, contradicting the definition of $c$. Needed: Hessians and Morse index, the Morse lemma for $C^2$ functions, and path concatenation in a metric space.

## Sources

- J. N. Murrell and K. J. Laidler, *Symmetries of activated complexes*, Transactions of the Faraday Society 64 (1968) 371, <https://doi.org/10.1039/tf9686400371>.
