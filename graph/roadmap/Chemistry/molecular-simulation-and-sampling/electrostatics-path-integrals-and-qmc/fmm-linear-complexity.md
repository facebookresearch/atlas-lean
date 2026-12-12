# Linear Complexity of the Fast Multipole Method

For $N$ charges with bounded density in a cube, the fast multipole method with an octree and expansion order $p=O(\log(1/\epsilon))$ computes all $N$ Coulomb potentials to absolute accuracy $\epsilon\sum_j|q_j|$ in $O(N\log(1/\epsilon)^c)$ operations, which is linear in $N$ at fixed accuracy.

Let $x_1,\dots,x_N$ be distinct points in the unit cube $[0,1)^3$ with charges $q_1,\dots,q_N\in\mathbb{R}$, put $A=\sum_j|q_j|$, and let $\Phi_i=\sum_{j\ne i}q_j/|x_i-x_j|$. Assume the quasi-uniformity bound: there is $\rho_0\ge1$ such that every dyadic subcube of side $\ell$ contains at most $\rho_0(N\ell^3+1)$ of the points. Fix a leaf capacity $s\ge1$ and let the octree be the uniform dyadic subdivision to depth $\lambda=\max(0,\lceil\log_8(N/s)\rceil)$. Two boxes of the same level are well separated if they are not adjacent (they share no boundary point). The fast multipole method of Greengard and Rokhlin, with expansions of order $p$, forms multipole expansions at the leaves, shifts them upward (multipole-to-multipole), converts them into local expansions across the interaction lists of well-separated boxes (multipole-to-local), shifts local expansions downward (local-to-local), and adds near-neighbor interactions directly at the leaves. Let $c\ge2$ be an exponent such that each translation operator costs $O(p^c)$ operations; $c=4$ for the original scheme and $c=3$ or less with rotation-based or exponential translations.

**Theorem.** There are absolute constants $C_0>0$ and $\theta\in(0,1)$, determined by the well-separatedness criterion, such that:

(a) *Accuracy.* For every $p\ge1$ the computed potentials $\widetilde\Phi_i$ satisfy

$$
\max_{1\le i\le N}|\widetilde\Phi_i-\Phi_i|\le C_0\,A\,\theta^{p}.
$$

(b) *Work.* The number of arithmetic operations is at most

$$
C_1\Bigl(N\,p^2+\Bigl(\frac{N}{s}+1\Bigr)p^c+N\rho_0^2s\Bigr),
$$

with $C_1$ an absolute constant.

(c) *Complexity.* Given $\epsilon\in(0,\frac12)$, the choice $p=\lceil\log(C_0/\epsilon)/\log(1/\theta)\rceil$ and fixed $s$ achieve absolute accuracy $\epsilon A$ with $O\bigl(N(\rho_0^2+\log(1/\epsilon)^c)\bigr)$ operations.

## Context

The fast multipole method turned the all-pairs Coulomb problem from quadratic to linear cost at controlled accuracy, and it underlies large-scale electrostatics in simulation and boundary-integral methods. Its complexity bound is the counterpart, for free space, of the $N\log N$ mesh methods.

## Depends on

None.

## Proof depends on

- [Greengard-Rokhlin Multipole Truncation Error Bound in 3D](fmm-multipole-truncation-error.md)

## Expansion

For accuracy, each source contributes to the potential at a given target either directly, through near-neighbor leaves, or through exactly one multipole-to-local conversion at one level. For well-separated boxes the ratio of cluster radius to target distance is bounded by an absolute constant below one, so the multipole and local truncation bounds give an error proportional to the cluster's absolute charge times $\theta^p$. Summing over the disjoint clusters bounds the total by $C_0A\theta^p$, using that multipole-to-multipole shifts of truncated expansions preserve the truncation bound. For work, the octree has $O(N/s)$ boxes, each with $O(1)$ children and at most $189$ boxes in its interaction list. Leaf formation and evaluation cost $O(p^2)$ per particle, translations cost $O(p^c)$ per box pair, and quasi-uniformity bounds leaf occupancy by $\rho_0(s+1)$, so the near field costs $O(N\rho_0^2s)$. Prerequisites: the multipole, local and translation truncation bounds, explicit multipole-to-local error bounds, combinatorics of interaction lists in octrees, and an operation-count model for the translation operators.

## Sources

- L. Greengard, V. Rokhlin, A fast algorithm for particle simulations, J. Comput. Phys. 73 (1987) 325-348. [doi:10.1016/0021-9991(87)90140-9](https://doi.org/10.1016/0021-9991%2887%2990140-9)
- L. Greengard, V. Rokhlin, A new version of the fast multipole method for the Laplace equation in three dimensions, Acta Numerica 6 (1997) 229-269. [doi:10.1017/S0962492900002725](https://doi.org/10.1017/S0962492900002725)
