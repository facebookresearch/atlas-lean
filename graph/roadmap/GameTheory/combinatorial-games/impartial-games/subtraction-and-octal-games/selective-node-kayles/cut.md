# Cutting a path deletes the selected vertex and its neighbors

With vertices indexed
from zero, cutting at $i$ leaves $i-1$ vertices on the left and $n-(i+2)$ on the right,
using truncated subtraction. Only nonempty remnants become components.

## Sources

- Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §1 (vertex deletion and path options).
