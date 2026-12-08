# Partial and full persistence of pointer structures

Any bounded-in-degree pointer data structure can be made partially or fully persistent with $O(1)$ amortized space and time overhead per update via node copying and fat-node version lists.

## Expansion

Break into purely functional persistent lists/trees (path copying), Driscoll–Sarnak–Sleator–Tarjan node-copying partial persistence, version-order maintenance for full persistence, and Okasaki's lazy amortized purely functional queues and deques.

## Sources

- Chris Okasaki, *Purely Functional Data Structures*, Cambridge University Press, 1998.
- James R. Driscoll, Neil Sarnak, Daniel D. Sleator, and Robert E. Tarjan, Making data structures persistent, *Journal of Computer and System Sciences* 38(1), 1989, pp. 86–124.
