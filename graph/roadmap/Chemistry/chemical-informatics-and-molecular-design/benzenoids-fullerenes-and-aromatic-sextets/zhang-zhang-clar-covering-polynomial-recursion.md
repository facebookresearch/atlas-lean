# Zhang–Zhang Clar covering polynomial recursion theorem

The Clar covering polynomial of a benzenoid counts Clar covers by their number of hexagons; it obeys a vertex-deletion recursion, is multiplicative over components, has constant term the Kekulé count and degree the Clar number.

Use benzenoid systems $B$, their hexagons and Kekulé structures as in the [John–Sachs determinant theorem](john-sachs-determinant-theorem-for-benzenoids.md), and the Clar number $\operatorname{Cl}(B)$ from the [Clar–Fries LP theorem](clar-fries-unimodularity-and-duality-theorem.md). For a subgraph $G$ of $B$ let $\mathcal H(G)$ be the set of hexagons of $B$ all six of whose edges lie in $G$. A *Clar cover* of $G$ is a spanning subgraph of $G$ each of whose components is either a single edge of $G$ or a hexagon in $\mathcal H(G)$. The *Clar covering polynomial* is

$$\zeta(G;x)=\sum_{C}x^{h(C)}\in\mathbb Z_{\ge0}[x],$$

summed over Clar covers $C$ of $G$, where $h(C)$ is the number of hexagon components of $C$.

**Theorem.** For subgraphs $G$ of a benzenoid system:

1. $\zeta(\varnothing;x)=1$, $\zeta(G;x)=0$ if $G$ has an isolated vertex, and $\zeta(G_1\sqcup G_2;x)=\zeta(G_1;x)\,\zeta(G_2;x)$.
2. For every vertex $u$ of $G$,

$$\zeta(G;x)=\sum_{w:\,uw\in E(G)}\zeta(G-u-w;x)+x\sum_{s\in\mathcal H(G),\ u\in V(s)}\zeta(G-V(s);x).$$

3. In particular, if $u$ has degree $2$ with neighbours $v,w$ and lies in exactly one hexagon $s\in\mathcal H(G)$, then $\zeta(G)=\zeta(G-u-v)+\zeta(G-u-w)+x\,\zeta(G-V(s))$.
4. For a benzenoid system $B$: $\zeta(B;0)=K(B)$; $\zeta(B;1)$ is the number of Clar covers; and if $K(B)>0$ then $\deg\zeta(B;x)=\operatorname{Cl}(B)$ and the leading coefficient is the number of Clar covers with $\operatorname{Cl}(B)$ hexagons, namely $\sum_{\mathcal S}K\big(B-\bigcup_{s\in\mathcal S}V(s)\big)$ summed over all Clar sets $\mathcal S$ of size $\operatorname{Cl}(B)$.

For benzene $\zeta=2+x$, and for naphthalene $\zeta=3+2x$.

## Context

Research-level mathematical chemistry. Zhang and Zhang introduced the Clar covering polynomial to package Kekulé structures and Clar's aromatic sextets in one generating function; the recursions make it computable by deleting one vertex or one hexagon at a time.

## Depends on

- [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md)
- [Abeledo–Atkinson Clar–Fries LP integrality and duality theorem](clar-fries-unimodularity-and-duality-theorem.md)

## Proof depends on

None.

## Expansion

(1) is immediate from the definition, using that $\mathcal H(G_1\sqcup G_2)=\mathcal H(G_1)\sqcup\mathcal H(G_2)$ for vertex-disjoint pieces. (2) In a Clar cover the vertex $u$ lies in exactly one component: an edge $uw$, leaving a Clar cover of $G-u-w$, or a hexagon $s\ni u$ of $\mathcal H(G)$, leaving a Clar cover of $G-V(s)$; one checks $\mathcal H(G-u-w)$ and $\mathcal H(G-V(s))$ are exactly the hexagons of $\mathcal H(G)$ avoiding the deleted vertices, so the correspondence is a bijection preserving the weight up to the factor $x$. (3) is (2) for a perimeter vertex of degree $2$. (4) Clar covers without hexagons are perfect matchings; a Clar cover with hexagon set $\mathcal S$ exists iff $\mathcal S$ is a Clar set, and then contributes one cover per perfect matching of the rest. Missing prerequisites on the graph: Clar covers of subgraphs of a benzenoid system with the inherited hexagon set, and the polynomial ring bookkeeping for the recursion.

## Sources

- Heping Zhang and Fuji Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Applied Mathematics 69 (1996), no. 1-2, 147–167. <https://doi.org/10.1016/0166-218x(95)00081-2>
