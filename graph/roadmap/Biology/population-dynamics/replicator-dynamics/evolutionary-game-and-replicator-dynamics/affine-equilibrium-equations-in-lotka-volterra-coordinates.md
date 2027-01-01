# Affine equilibrium equations in Lotka–Volterra coordinates

**Lemma (equilibrium case of Hofbauer–Sigmund, Theorem 3).** Let $n\ge 2$ be an integer and let $A=(a_{ij})$ be a real $n\times n$ payoff matrix. Let $S_n$ be the simplex of nonnegative vectors in $\mathbb{R}^n$ whose coordinates sum to $1$, and let $x=(x_1,\ldots,x_n)\in S_n$ have all coordinates positive. For $1\le i,j<n$, set $y_i=x_i/x_n$, $r_i=a_{in}-a_{nn}$, and $c_{ij}=a_{ij}-a_{nj}$. Write $y=(y_1,\ldots,y_{n-1})\in\mathbb{R}^{n-1}$, $r=(r_1,\ldots,r_{n-1})\in\mathbb{R}^{n-1}$, and $C=(c_{ij})_{1\le i,j<n}$. Then $x$ is a rest point of the replicator equation $\dot x_i=x_i((Ax)_i-x^T Ax)$ for $1\le i\le n$ if and only if $r+Cy=0$.

The coordinate map $x\mapsto y$ is a bijection from $\{x\in S_n:x_n>0\}$ onto the nonnegative orthant in $\mathbb{R}^{n-1}$. It takes replicator orbits on that domain onto orbits of the Lotka–Volterra system $\dot y_i=y_i(r_i+\sum_{j=1}^{n-1}c_{ij}y_j)$ for $1\le i<n$, with a change of time. Thus the orbit through $x$ is a singleton exactly when the orbit through $y$ is. Since every $y_i$ is positive, all Lotka–Volterra velocities vanish exactly when $r+Cy=0$.

## Depends on

- [Rest point of the replicator equation](../is-rest-point.md)

## Proof depends on

- [Generalized Lotka–Volterra vector field](../../replicator-and-lotka-volterra-equivalence/lv-field.md)
- [Orbital equivalence, replicator to Lotka–Volterra](../../replicator-and-lotka-volterra-equivalence/replicator-orbit-equiv-lotka-volterra.md)
- [Orbital equivalence, Lotka–Volterra to replicator](../../replicator-and-lotka-volterra-equivalence/lotka-volterra-orbit-equiv-replicator.md)

## Sources

- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. 40 (2003), 479–519, §2.4, Theorem 3 and equation (10), p. 484. <https://doi.org/10.1090/S0273-0979-03-00988-1>
