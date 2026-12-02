# Regularizing a polygon by centroid moves

**Question as posed (TOPP 60).** Starting with a polygon, move just one vertex at a time along its line through the current mean of all vertex positions. Can one reach a regular polygon after finitely many moves, with vertices chosen in any order and possibly moved repeatedly?

## Depends on

The arithmetic mean of all vertices of the current polygon and the line from the moving vertex to that mean.

- [Centroid](../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md): apply the arithmetic mean to the finite family of vertex positions.

## Proof depends on

The question does not assume an answer.

## Expansion

Recompute the centroid of the vertices after each move. It is not the area centroid, and only one vertex moves at a time.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60).
