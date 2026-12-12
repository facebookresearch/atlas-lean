# Tay-Whiteley Body-Hinge Rigidity Theorem

A multigraph realized generically as rigid bodies joined by codimension-two hinges in $\mathbb{R}^d$ is infinitesimally rigid exactly when replacing each edge by $D-1$ parallel copies, with $D=\binom{d+1}{2}$, yields $D$ edge-disjoint spanning trees.

Let $d\ge 2$, $D=\binom{d+1}{2}$, and let $G=(V,E)$ be a finite loopless multigraph. Each vertex is a rigid body whose infinitesimal motions form $\mathfrak{se}(d)$, the $D$-dimensional space of maps $x\mapsto Ax+t$ with $A$ real skew-symmetric and $t\in\mathbb{R}^d$. A body-hinge realization assigns to each edge $e$ a $(d-2)$-dimensional affine subspace $H_e\subset\mathbb{R}^d$, the hinge, and $\mathfrak{h}_e\subseteq\mathfrak{se}(d)$ denotes the one-dimensional space of infinitesimal isometries fixing $H_e$ pointwise (infinitesimal rotations about $H_e$). An infinitesimal motion is a map $S:V\to\mathfrak{se}(d)$ with $S(u)-S(v)\in\mathfrak{h}_e$ for every edge $e$ with endpoints $u,v$; the realization is infinitesimally rigid if every infinitesimal motion is constant on $V$. A realization is generic if the hinges are spanned by points whose coordinates are algebraically independent over $\mathbb{Q}$. For an integer $k\ge 1$, $kG$ replaces every edge by $k$ parallel copies.

**Theorem.** $G$ has an infinitesimally rigid body-hinge realization in $\mathbb{R}^d$, equivalently every generic body-hinge realization of $G$ is infinitesimally rigid, if and only if $(D-1)G$ contains $D$ edge-disjoint spanning trees. For $d=3$: five copies of each edge must contain six edge-disjoint spanning trees; for $d=2$ (bodies pinned at points): two copies must contain three.

## Context

Body-hinge frameworks model molecules as rigid atom clusters linked by rotatable bonds and mechanical linkages as rigid links joined by revolute joints. The theorem reduces their generic rigidity to a tree-packing count and is the combinatorial backbone of the molecular conjecture.

## Depends on

None.

## Proof depends on

- [Tay Body-Bar Rigidity Theorem](tay-body-bar-rigidity.md)

## Expansion

A hinge constraint $S(u)-S(v)\in\mathfrak{h}_e$ is equivalent to $D-1$ independent linear conditions, which can be realized by $D-1$ bars between the two bodies whose lines all meet $H_e$ in a suitable way, so a body-hinge framework is a body-bar framework on $(D-1)G$ with bars in special position. Necessity follows from Tay's body-bar theorem, or directly from the partition count. Sufficiency requires showing that the special bar positions forced by hinges still achieve the generic body-bar rank; Tay does this by an inductive construction of $(n-2,2)$-frameworks, and Whiteley by a matroid-union argument representing each hinge by $D-1$ generic screws in the annihilator of a line in the screw space. Needed prerequisites: Plücker and screw coordinates in $\Lambda^2\mathbb{R}^{d+1}$, the description of $\mathfrak{h}_e$ and its annihilator, Tay's body-bar theorem, the Nash-Williams-Tutte theorem, and the matroid union theorem with generic representations.

## Sources

- [T.-S. Tay, Linking (n-2)-dimensional panels in n-space II: (n-2,2)-frameworks and body and hinge structures, Graphs and Combinatorics 5 (1989) 245-273](https://doi.org/10.1007/BF01788678)
- [W. Whiteley, The union of matroids and the rigidity of frameworks, SIAM Journal on Discrete Mathematics 1 (1988) 237-255](https://doi.org/10.1137/0401025)
