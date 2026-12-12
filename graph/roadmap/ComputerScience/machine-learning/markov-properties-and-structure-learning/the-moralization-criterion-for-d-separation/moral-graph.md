# Moral graph on a vertex set

For a Bayesian network $b$ on vertices $\{0, \dots, n-1\}$ and
a set $A$ of vertices, the moral graph on $A$ makes distinct $i, j \in A$ adjacent when they are
adjacent in the skeleton of $b$ (an edge in either direction), or they are both parents of a common
child in $A$. Vertices outside $A$ are isolated.

## Sources

- Steffen L. Lauritzen, *Elements of Graphical Models*, lectures from the XXXVIth International Probability Summer School in Saint-Flour, 2006, notes of September 4, 2011, Section 2.3, p. 19 (the moral graph of a directed acyclic graph), https://www.stats.ox.ac.uk/~steffen/teaching/gm10/stflournotes.pdf.
