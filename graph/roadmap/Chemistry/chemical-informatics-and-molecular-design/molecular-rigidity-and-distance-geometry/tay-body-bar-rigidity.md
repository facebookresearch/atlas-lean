# Tay Body-Bar Rigidity Theorem

A multigraph realized generically as rigid bodies joined by bars in $\mathbb{R}^d$ is infinitesimally rigid exactly when it contains $\binom{d+1}{2}$ edge-disjoint spanning trees; in three-space this is the six-tree condition.

Let $d\ge 1$, $D=\binom{d+1}{2}$, and let $G=(V,E)$ be a finite loopless multigraph. Each vertex is a rigid body in $\mathbb{R}^d$ whose infinitesimal motions are the elements of $\mathfrak{se}(d)$, maps $x\mapsto Ax+t$ with $A$ real skew-symmetric and $t\in\mathbb{R}^d$; this space has dimension $D$. Orient each edge. A body-bar realization assigns to each edge $e$ from $u$ to $v$ two distinct points $a_e,b_e\in\mathbb{R}^d$, the ends of a bar attached to body $u$ at $a_e$ and to body $v$ at $b_e$. An infinitesimal motion is a map $S:V\to\mathfrak{se}(d)$ with

$$
(a_e-b_e)\cdot\bigl(S(u)(a_e)-S(v)(b_e)\bigr)=0 \qquad\text{for every edge } e \text{ from } u \text{ to } v ,
$$

and the realization is infinitesimally rigid if every infinitesimal motion is constant on $V$. A realization is generic if the $2d|E|$ coordinates of its attachment points are algebraically independent over $\mathbb{Q}$, and $G$ is generically rigid as a body-bar framework in $\mathbb{R}^d$ if some generic realization is infinitesimally rigid (then every generic one is).

**Theorem.** $G$ is generically rigid as a body-bar framework in $\mathbb{R}^d$ if and only if $G$ contains $D$ edge-disjoint spanning trees. Moreover, $G$ is generically minimally rigid (rigid, and not rigid after deleting any edge) if and only if $|E|=D(|V|-1)$ and $E$ is the union of $D$ edge-disjoint spanning trees. For $d=3$ the condition reads: $G$ contains $6$ edge-disjoint spanning trees.

## Context

Body-bar frameworks model molecules and mechanisms built from rigid clusters joined by single distance constraints. Tay's theorem makes their generic rigidity a matroid-union property computable in polynomial time, and it is the base case for body-hinge and molecular rigidity.

## Depends on

None.

## Proof depends on

None.

## Expansion

Necessity: for a partition $\mathcal{P}$ of $V$, motions constant on each part form a space of dimension $D|\mathcal{P}|$ on which only bars joining different parts impose conditions, so rigidity needs at least $D(|\mathcal{P}|-1)$ crossing edges for every $\mathcal{P}$, which by the Nash-Williams-Tutte theorem is equivalent to $D$ edge-disjoint spanning trees. Sufficiency: each bar is represented by the Plücker coordinate vector of its line in $\Lambda^2\mathbb{R}^{d+1}\cong\mathbb{R}^D$, and a Laplace expansion of a maximal minor of the rigidity matrix writes it as a signed sum over ordered decompositions into $D$ spanning trees of products of tree determinants; for generic attachment points some term survives and no cancellation occurs. Needed prerequisites: screw and Plücker coordinates, the Nash-Williams-Tutte tree-packing theorem, the Laplace and Cauchy-Binet expansions, algebraic independence arguments for genericity, and the matroid union theorem for the minimal-rigidity clause.

## Sources

- [T.-S. Tay, Rigidity of multigraphs I: linking rigid bodies in n-space, Journal of Combinatorial Theory Series B 36 (1984) 95-112](https://doi.org/10.1016/0095-8956%2884%2990016-9)
