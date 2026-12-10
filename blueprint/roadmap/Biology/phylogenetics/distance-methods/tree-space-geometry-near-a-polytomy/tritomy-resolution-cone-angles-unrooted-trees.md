# Tritomy resolution-cone angles, unrooted trees

This page is about the space of unrooted tree metrics near a tree with a single tritomy, a node of degree four. It asks for the angle between the cones of two of the three binary resolutions of the tritomy, measured in the plane orthogonal to the cone of the tritomy tree.

Identify a dissimilarity map on a leaf set $X = [n]$ (a symmetric function on pairs of leaves that is $0$ on equal pairs) with a vector in $\mathbb R^{n(n-1)/2}$, whose coordinates are indexed by unordered pairs $\{i,j\}$; $e_{ij}$ is the vector with $1$ in coordinate $\{i,j\}$ and $0$ elsewhere. For disjoint $A_1,\dots,A_k \subseteq X$ let $\delta_{A_1|\cdots|A_k} = \sum e_{ij}$ over pairs $i,j$ in different blocks. A **split** $A|B$ is a partition of $X$ into two blocks, and $\delta_{A|B}$ is the split pseudometric, with $\|\delta_{A|B}\|_2^2 = |A|\,|B|$. Each edge of a phylogenetic $X$-tree $T$ gives the split of the leaves into the two parts left when the edge is removed. The tree metrics compatible with $T$ form a simplicial cone $C_T$ with extreme rays $\{\delta_{A|B} : A|B \text{ a split of } T\}$.

Let $T$ have a single **tritomy**, a node of degree $4$, and no other polytomy. Removing the tritomy leaves four parts, whose leaf sets form a partition $A|B|C|D$ of $X$. A **resolution** of $T$ is one of the three binary trees that become $T$ when their new edge is contracted; in the split $X \cup Y \,|\, \text{rest}$ of a resolution, $\text{rest}$ is the union of the other two blocks. The cone $C_T$ is the common facet of the three cones of its binary resolutions, and near a generic point of $C_T$ tree space looks like $\mathbb R^{\dim C_T} \times K_T$, where $\dim C_T$ is the dimension of $C_T$ and $K_T$ is a fan of three rays in a $2$-dimensional plane orthogonal to $C_T$ (so $\operatorname{span} K_T$ is $2$-dimensional). The **angle between two resolution cones** is the angle between their rays in $K_T$.

**Theorem.** If the tritomy of an unrooted tree splits the leaves into $A|B|C|D$ with sizes $a,b,c,d$, and $T_{XY}$ is the resolution with the split $X \cup Y \,|\, \text{rest}$, then the angle between $C_{T_{AB}}$ and $C_{T_{AC}}$ is

$$\arccos\Big(-\frac{bc + ad}{\sqrt{(a+b)(a+c)(b+d)(c+d)}}\Big).$$

For unrooted trees equality of the angles is not tied to balanced sizes: for sizes $(a,b,c,d) = (k,1,1,1)$ the formula gives cosine $-\frac{1+k}{2(k+1)} = -\frac12$ for each of the three pairs, so all three angles are $120^\circ$ for every $k$.

## Expansion

The angle is the normalized inner product of the components orthogonal to $C_T$ of the directions that the two resolution cones add to $\operatorname{span} C_T$. They are computed after choosing an orthogonal basis of $\operatorname{span} C_T$ adapted to the four clades.

## Sources

- Ruth Davidson, Seth Sullivant, "Distance-based phylogenetic methods around a polytomy", arXiv (2013). Section 3.2, Theorem 3.8. <https://doi.org/10.48550/arXiv.1307.5908>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 11(2) (2014), 325–335, <https://doi.org/10.1109/tcbb.2014.2309592>; locators above refer to the arXiv version.
