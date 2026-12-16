# Edelsbrunner–O'Rourke–Seidel construction of simple hyperplane arrangements

The full face incidence structure of a simple arrangement of n hyperplanes in fixed dimension d can be built incrementally in O(n^d) time and space, which matches its size.

**Theorem (Edelsbrunner, O'Rourke and Seidel, 1986).** Let $d \ge 2$ be fixed. Running times are in the real RAM model (exact arithmetic on real numbers at unit cost). Let $H$ be a set of $n \ge d$ hyperplanes in $\mathbb{R}^d$ forming a *simple* arrangement: every $d$ of them meet in exactly one point and no $d + 1$ of them have a common point. The *incidence graph* of $\mathcal{A}(H)$ has one node for each face of each dimension $0, \dots, d$, bounded or unbounded, labelled with its dimension and with the hyperplanes of $H$ containing it, and an arc between two faces whose dimensions differ by one and one of which lies in the closure of the other. This incidence graph can be constructed from the coefficients of the hyperplanes in $O(n^d)$ time and space. Since a simple arrangement has $\Theta(n^d)$ faces, the bound is optimal.

Degenerate arrangements (parallel hyperplanes, or more than $d$ hyperplanes through a point) are not covered by this statement. For them the insertion step must also update lower-dimensional faces that the new hyperplane contains or touches without entering the incident full-dimensional cells. The planar case, insertion of a line into a line arrangement, is the case $d = 2$.

## Expansion

Build $\mathcal{A}$ of the first $d$ hyperplanes directly and insert the others one at a time. Let $H_i$ be the hyperplanes inserted so far and $h$ the next one. Because $H_i \cup \{h\}$ is simple, $h$ contains no vertex of $\mathcal{A}(H_i)$, and it meets each face $f$ of $\mathcal{A}(H_i)$ either not at all or transversally in its relative interior. In the second case $f$ is replaced by $f \cap h^+$, $f \cap h^-$ and the new face $f \cap h$ of one dimension less, and the incidences are updated locally. A first face met by $h$ is found in $O(i)$ time: the line $\lambda$ through $d - 1$ hyperplanes of $H_i$ meets $h$ in one point, which lies in the relative interior of one of the $O(i)$ edges of $\mathcal{A}(H_i)$ on $\lambda$. From there, a graph search through the incidence graph visits exactly the faces met by $h$ together with the faces of their closures. Its cost is proportional to the complexity of the zone of $h$ in $\mathcal{A}(H_i)$, which is $O(i^{d-1})$ by the zone theorem for hyperplane arrangements. Summing over $i \le n$ gives $O(n^d)$.

The zone theorem used here is the corrected version of Edelsbrunner, Seidel and Sharir. The original paper's proof of the zone bound for $d \ge 3$ contained an error, while the incremental algorithm and its analysis given the zone bound are unaffected.

Key unstated prerequisites needed before this node is ready for formalization:

- Incidence graphs of hyperplane arrangements and the local update when a face is split by a transversal hyperplane
- The zone theorem for hyperplane arrangements (complexity $O(n^{d-1})$), in its corrected form
- Connectivity, in the incidence graph, of the set of faces met by a hyperplane in general position
- Sign tests of points against hyperplanes in the real RAM

## Depends on

- [Incremental construction of a line arrangement](../../arrangements-and-duality/incremental-construction-of-a-line-arrangement.md)
- [Complexity of a simple line arrangement](../../arrangements-and-duality/complexity-of-a-simple-line-arrangement.md)

## Proof depends on

- [Incremental construction of a line arrangement](../../arrangements-and-duality/incremental-construction-of-a-line-arrangement.md)
- [Complexity of a simple line arrangement](../../arrangements-and-duality/complexity-of-a-simple-line-arrangement.md)
- [Zone theorem for line arrangements](../../arrangements-and-duality/zone-theorem-for-line-arrangements.md)
- [Zone theorem for hyperplane arrangements](zone-theorem-for-hyperplane-arrangements.md)

## Sources

- H. Edelsbrunner, J. O'Rourke and R. Seidel, "Constructing arrangements of lines and hyperplanes with applications", *SIAM Journal on Computing* 15(2) (1986), 341–363, [https://doi.org/10.1137/0215024](https://doi.org/10.1137/0215024) (main theorem, stated in the abstract).
- H. Edelsbrunner, R. Seidel and M. Sharir, "On the zone theorem for hyperplane arrangements", *SIAM Journal on Computing* 22(2) (1993), 418–429, [https://doi.org/10.1137/0222031](https://doi.org/10.1137/0222031) (corrected proof of the zone theorem, stated in the abstract).
