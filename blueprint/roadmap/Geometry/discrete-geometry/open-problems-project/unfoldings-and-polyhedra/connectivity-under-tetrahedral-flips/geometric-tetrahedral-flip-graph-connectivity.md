# Connectivity and isolated nodes in the geometric tetrahedral flip graph

Let $A\subset\mathbb R^3$ be a finite point set with three-dimensional convex hull and no four points coplanar. Form a graph whose nodes are geometric tetrahedralizations of $\operatorname{conv}(A)$ with vertex set exactly $A$. Two nodes are adjacent if one is obtained from the other by a geometric 2-to-3 or 3-to-2 flip. Is this graph always connected? When it has more than one node, can a node be isolated?

A 2-to-3 flip replaces two tetrahedra sharing a triangular face by three tetrahedra sharing an edge, using the same five vertices and filling the same region with the same boundary. A 3-to-2 flip is the inverse move. The replacement must be a valid geometric tetrahedralization; an abstract change of incidence data is not enough. Every site of $A$ stays fixed and present throughout.

## Depends on

- [General position of affine points](../../../part-01/convex-and-general-position-of-point-sets/is-general-position.md), for the no-four-coplanar condition.

## Proof depends on

The questions do not assume an answer.

## Expansion

Do not restrict the nodes to regular tetrahedralizations. The [fixed-vertex connectivity theorem for regular triangulations](fixed-vertex-flip-connectivity-for-regular-triangulations.md) covers that restricted graph, not the full graph here. Moves that insert or delete a vertex are not permitted.

## Sources

- [The Open Problems Project, problem 28](https://topp.openproblem.net/p28), for the geometric three-dimensional connectivity and isolated-node questions.
