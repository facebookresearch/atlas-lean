# Tritomy resolution-cone angles, equidistant trees

This page is about equidistant (ultrametric) tree space near a ranked rooted tree with a single tritomy. It asks for the angle between the cones of two of the three binary resolutions of the tritomy, measured in the plane orthogonal to the cone of the tritomy tree.

Identify a dissimilarity map on a leaf set $X = [n]$ (a symmetric function on pairs of leaves that is $0$ on equal pairs) with a vector in $\mathbb R^{n(n-1)/2}$, whose coordinates are indexed by unordered pairs $\{i,j\}$; $e_{ij}$ is the vector with $1$ in coordinate $\{i,j\}$ and $0$ elsewhere. For disjoint $A_1,\dots,A_k \subseteq X$ let $\delta_{A_1|\cdots|A_k} = \sum e_{ij}$ over pairs $i,j$ in different blocks; for disjoint $U, V$ this gives $\|\delta_{U|V}\|_2^2 = |U|\,|V|$.

A tree metric is **equidistant** if some point of the tree, the root, is at the same distance from every leaf. A **ranked** tree is a rooted phylogenetic $X$-tree with a rank ordering of its internal vertices. It corresponds to a chain of set partitions $\pi_n \lessdot \pi_{n-1} \lessdot \cdots \lessdot \pi_1$ of $X$, from the partition $\pi_n$ into singletons to $\pi_1 = X$, where each partition merges blocks of the one before it. Equidistant (ultrametric) tree metrics compatible with a ranked rooted tree $T$ form a simplicial cone $C_T$ with extreme rays $\delta_{\pi_2},\dots,\delta_{\pi_n}$ along its chain of partitions.

Let $T$ have a single **tritomy**, a node with three children, and no other polytomy. Its **daughter clades** are the sets of leaves below the three children. A **resolution** of $T$ is one of the three binary trees that become $T$ when their new edge is contracted. The cone $C_T$ is the common facet of the three cones of its binary resolutions, and near a generic point of $C_T$ tree space looks like $\mathbb R^{\dim C_T} \times K_T$, where $\dim C_T$ is the dimension of $C_T$ and $K_T$ is a fan of three rays in a $2$-dimensional plane orthogonal to $C_T$ (so $\operatorname{span} K_T$ is $2$-dimensional). The **angle between two resolution cones** is the angle between their rays in $K_T$.

**Theorem.** If the tritomy of a ranked rooted tree has daughter clades $A, B, C$ of sizes $a, b, c$, and $T_{XY}$ denotes the resolution in which $X \cup Y$ is a clade, then the angle between $C_{T_{AC}}$ and $C_{T_{BC}}$ is

$$\arccos\Big(\frac{-c}{\sqrt{(a+c)(b+c)}}\Big).$$

For equidistant trees the three angles are equal ($120^\circ$) only when $a = b = c$; otherwise the angles are unequal, so the regions of data space mapped to each resolution have unequal size.

## Expansion

$\operatorname{span} C_{T_{AB}}$ adds to $\operatorname{span} C_T$ one direction, whose component orthogonal to $C_T$ is the rejection of $\delta_{A|C} + \delta_{B|C}$ from $\delta_{A|B} + \delta_{A|C} + \delta_{B|C}$. Because $\delta_{A|B}, \delta_{A|C}, \delta_{B|C}$ have disjoint supports, this is

$$p_{AB} = -\frac{ac + bc}{ab + ac + bc}\,\delta_{A|B} + \frac{ab}{ab+ac+bc}\,(\delta_{A|C} + \delta_{B|C}),$$

and $p_{AB} + p_{AC} + p_{BC} = 0$, so $K_T$ is planar. The angle formula is the normalized inner product of two of these vectors, computed using $\|\delta_{X|Y}\|^2 = |X||Y|$.

## Sources

- Ruth Davidson, Seth Sullivant, "Distance-based phylogenetic methods around a polytomy", arXiv (2013). Section 3.1, Theorem 3.5. <https://doi.org/10.48550/arXiv.1307.5908>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 11(2) (2014), 325–335, <https://doi.org/10.1109/tcbb.2014.2309592>; locators above refer to the arXiv version.
