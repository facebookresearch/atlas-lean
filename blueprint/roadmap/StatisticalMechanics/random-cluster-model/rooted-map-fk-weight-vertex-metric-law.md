# Rooted Map FK weight vertex Metric Law

Construct the finite rooted planar-map FK law and its measured vertex metric space
for `m > 0` and positive real `q`.

The construction returns a PMF on decorated rooted-map classes with mass
`q ^ (k(A) + (|A| - |V|) / 2)` divided by the partition function, which sums once per
class. Components include isolated vertices and the exponent uses real arithmetic.
The selected edge set retains loops and parallel edges.

The observation forgets the root and selected edges, uses full-map shortest-path
distances, and pushes uniform dart mass to vertices. Each vertex has its incident-dart
count divided by `2m` as mass; loops contribute two darts. The observation takes values
in the quotient by distance- and mass-preserving bijections. Its pushforward PMF is
`vertexMetricLaw`. These are the finite construction's specified conventions.
