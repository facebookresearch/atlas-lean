# Counts

The counts of repeated insertions, minimum extractions, strict key decreases, and out-neighbor
entries scanned, together with accesses to the tentative-distance and settled table and to the
input graph. An adjacency list is fetched once per extraction and its entries count with
multiplicity, including loops. Graph accesses also include enumerated vertices and edge weights.
Copying out the final distances is not part of these counts.
