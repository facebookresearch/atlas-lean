# Critical point at infinity in a fixed direction

Let $X\subseteq\mathbb C^d$ be a complex algebraic pole set with a chosen Whitney stratification, and let $R\subseteq(\mathbb C^\times)^d\times\mathbb P^{d-1}(\mathbb C)$ be its [critical incidence](critical-incidence-of-a-stratified-pole-set.md). Embed $(\mathbb C^\times)^d$ in $\mathbb P^d(\mathbb C)$ by $z\mapsto[1:z]$. Give $\mathbb P^d(\mathbb C)$ and $\mathbb P^{d-1}(\mathbb C)$ the [quotient topology](../../../../../Topology/topological-spaces/topology-of-projective-spaces/quotient-topology-on-projective-space.md) coming from the usual topology of $\mathbb C^{d+1}$ and $\mathbb C^d$, and their product the product topology, and let $\overline R$ be the closure of the image of $R$ in $\mathbb P^d(\mathbb C)\times\mathbb P^{d-1}(\mathbb C)$.

For a nonzero real direction $r$, a **critical point at infinity** in the direction $[r]$ is a point $(P,[r])$ of $\overline R$ such that $P$ is not the image of a point of $(\mathbb C^\times)^d$: in homogeneous coordinates $[Z_0:\cdots:Z_d]$, either $P$ lies at infinity, $Z_0=0$, or $P$ lies on a coordinate hyperplane $Z_j=0$ with $j\ge1$. The points of $R$ approaching $(P,[r])$ may have directions other than $[r]$.

## Depends on

- [Projective space](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Quotient topology on projective space](../../../../../Topology/topological-spaces/topology-of-projective-spaces/quotient-topology-on-projective-space.md)
- [Critical incidence of a stratified pole set](critical-incidence-of-a-stratified-pole-set.md)
- [Whitney stratification of a closed set](whitney-stratification-of-a-closed-set.md)

## Proof depends on

None.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §7.5.1, the binary relation $R$ and Definition 7.42 with the description after it, printed p. 230; §8.2.3, Remark 8.17 on affine points as those with $Z_0=1$ and points at infinity as those with $Z_0=0$, printed p. 249, and the remarks that critical points at infinity in a direction $r$ are limits of critical points in directions approaching $r$ and also occur when one of the variables is zero, printed p. 250. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
