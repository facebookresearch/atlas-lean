# MacMahon Kekule Count of Hexagon-Shaped Benzenoids

The number of Kekule structures of the hexagon-shaped benzenoid with sides $a,b,c,a,b,c$ equals MacMahon's number of plane partitions fitting in an $a\times b\times c$ box.

Let $a,b,c$ be positive integers. In the regular triangular lattice of the plane, let $\mathcal{H}(a,b,c)$ be the semiregular hexagon whose six sides, in cyclic order, consist of $a,b,c,a,b,c$ unit lattice segments and whose interior angles are all $120^\circ$. The hexagon-shaped benzenoid $O(a,b,c)$ is the graph whose vertices are the unit triangles contained in $\mathcal{H}(a,b,c)$, two triangles being adjacent when they share a side. It is a benzenoid graph with $2(ab+bc+ca)$ vertices and $ab+bc+ca-a-b-c+1$ hexagons (one for each lattice point interior to $\mathcal{H}(a,b,c)$); for example $O(1,1,1)$ is benzene and $O(2,2,2)$ is coronene. Let $K(G)$ denote the number of perfect matchings (Kekule structures) of a graph $G$.

Theorem. For all positive integers $a,b,c$,

$$
K\bigl(O(a,b,c)\bigr)=\prod_{i=1}^{a}\prod_{j=1}^{b}\prod_{k=1}^{c}\frac{i+j+k-1}{i+j+k-2}.
$$

Every denominator satisfies $i+j+k-2\ge 1$. The right side equals the number of plane partitions with at most $a$ rows, at most $b$ columns and all parts at most $c$, and also equals $\prod_{i=1}^{a}\prod_{j=1}^{b}\frac{i+j+c-1}{i+j-1}$.

## Context

Kekule structure counts measure the resonance stabilization of benzenoid hydrocarbons, and this closed formula covers the whole compact family of hexagon-shaped benzenoids, giving $K=2$ for benzene and $K=20$ for coronene. It is the classical meeting point of resonance theory with lozenge tilings and plane partitions.

## Depends on

None.

## Proof depends on

None.

## Expansion

A perfect matching of $O(a,b,c)$ pairs every unit triangle with an edge-adjacent one, and each such pair is a lozenge, so Kekule structures correspond bijectively to lozenge tilings of $\mathcal{H}(a,b,c)$. Lozenge tilings of $\mathcal{H}(a,b,c)$ correspond bijectively to stacks of unit cubes in an $a\times b\times c$ box (plane partitions), or alternatively to families of $c$ non-intersecting lattice paths. The Lindstrom-Gessel-Viennot lemma expresses the path count as a determinant of binomial coefficients, which is evaluated to MacMahon's product by induction or by Dodgson (Kuo) condensation. Prerequisites: a coordinatization of the triangular lattice and of the region $\mathcal{H}(a,b,c)$, the triangle-adjacency description of the benzenoid with its vertex and hexagon counts, the matching-to-tiling and tiling-to-plane-partition bijections, the Lindstrom-Gessel-Viennot lemma, and MacMahon's box formula.

## Sources

- S. J. Cyvin, I. Gutman, Kekule Structures in Benzenoid Hydrocarbons, Lecture Notes in Chemistry 46, Springer (1988), chapter on hexagon-shaped benzenoids. [doi:10.1007/978-3-662-00892-8](https://doi.org/10.1007/978-3-662-00892-8)
- G. David, C. Tomei, The problem of the calissons, American Mathematical Monthly 96 (1989) 429-431. [doi:10.1080/00029890.1989.11972212](https://doi.org/10.1080/00029890.1989.11972212)
